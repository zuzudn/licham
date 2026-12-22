#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Lịch Âm & Lịch Vạn Niên Việt Nam Pro (v4.0) — Giao diện Trực quan + Tự kiểm / Tự sửa / Tự hoàn thiện
- Xuất đồng thời:
  1. LichAm_VN.ics  : Tương thích ngược 100% URL cũ trên iPhone Calendar, nâng cấp chế độ
                      Multi-Row Card-on-Grid (① ② ③) giúp đọc ngày Âm, điểm, đánh giá 6 việc lớn,
                      hướng xuất hành & giờ đẹp NGAY TRÊN BẢNG LỊCH mà không cần chạm mở chi tiết.
                      Hỗ trợ icon Unicode màu (pha Trăng, 12 Con Giáp, Tiết khí, La bàn, Công việc)
                      và thuật toán gập dòng UTF-8 75 bytes bảo toàn cụm emoji (grapheme-safe).
  2. index.html     : Web App "Lịch Vạn Niên Visual" (một file tĩnh duy nhất cho GitHub Pages / Safari)
                      hiển thị SỐ LỊCH ÂM NHỎ NGAY DƯỚI LỊCH DƯƠNG, đồ họa SVG pha Trăng thiên văn,
                      SVG La bàn hướng Hỷ/Tài/Hạc Thần, tờ lịch block xé tay & bộ lọc ngày tốt theo tuổi.
  3. README.md      : Dashboard Markdown tự cập nhật phân bố ngày & gợi ý ngày đẹp 60 ngày tới.
- Tự kiểm – Tự sửa – Tự hoàn thiện:
  * sanitize_config(): tự lọc mục custom sai định dạng, kiểm tra chế độ hiển thị & số năm hợp lệ.
  * Plugin Nhị Thập Bát Tú (28 sao) có kiểm chứng mâu thuẫn ngũ hành thứ -> tự tắt nếu mốc sai.
  * Atomic write (.tmp -> astronomical + semantic + multi-row + grapheme-safe RFC 5545 verifier
    -> auto_repair_ics_bytes() tự sửa BOM / LF / ký tự điều khiển / dòng > 75B -> os.replace()).
  * HTML/JSON integrity verifier đảm bảo index.html hợp lệ trước khi ghi đè bản đang chạy.
"""

import argparse
import html
import json
import math
import os
import re
import tempfile
import unicodedata
from collections import Counter
from datetime import date, datetime, timedelta, timezone

# ==============================================================================
# CẤU HÌNH NGƯỜI DÙNG
# ==============================================================================
VERSION = "4.0"
DEFAULT_START_YEAR = 2026
DEFAULT_END_YEAR = 2030          # 5 năm trượt (tối ưu tốc độ tải & dung lượng khi dùng 3 dòng/ngày)
DEFAULT_ROLLING_YEARS = 5
DEFAULT_OUTPUT_FILE = "LichAm_VN.ics"
CALENDAR_NAME = "Lịch Âm & Ngày Tốt VN"
CALENDAR_COLOR = "#D97706"       # Cam ấm (RFC 7986)

# Chế độ hiển thị ngay trên bảng Lịch iPhone (không cần bấm vào xem chi tiết):
#   "compact"  : 1 dòng/ngày (rất nhẹ, chỉ hiện tóm tắt trên lưới)
#   "balanced" : 2 dòng/ngày (① Ngày + Điểm + Giáp | ② Việc lớn + Hướng/Giờ)
#   "full"     : 3 dòng/ngày (① Ngày + Điểm | ② 6 việc lớn/Cảnh báo | ③ Hướng + Giờ đẹp) [khuyên dùng]
GRID_DISPLAY_MODE = "full"

# Hiển thị đủ phần Giờ Hắc Đạo trong mục chi tiết (DESCRIPTION) của dòng ①
SHOW_HAC_DAO_HOURS = True

# Ngày giỗ / kỷ niệm riêng theo Âm lịch: (ngày, tháng): "Tên sự kiện"
# Ví dụ: {(12, 8): "Giỗ Ông Nội", (29, 9): "Kỷ niệm gia đình"}
CUSTOM_LUNAR_EVENTS = {}

# Ngày kỷ niệm riêng theo Dương lịch: (ngày, tháng): "Tên sự kiện"
CUSTOM_SOLAR_EVENTS = {}

# Nhắc hẹn tự động (VALARM) CHỈ áp dụng cho sự kiện trong CUSTOM_*_EVENTS (gắn trên dòng ①)
ENABLE_CUSTOM_REMINDER = True
REMINDER_DAYS_BEFORE = 1
REMINDER_HOUR = 7

# Plugin Nhị Thập Bát Tú (28 sao) — mặc định tắt để tránh lệch mốc khi chưa đối chiếu.
# Để bật: điền 1 ngày dương lịch (YYYY-MM-DD) và tên sao lấy từ app Lịch Vạn Niên của bạn.
STAR_28_ANCHOR_DATE = None
STAR_28_ANCHOR_NAME = None

# ==============================================================================
# BẢNG TRA CỨU & ICON TRỰC QUAN (Ngọc Hạp Thông Thư + UTC+7)
# ==============================================================================
CAN = ["Giáp", "Ất", "Bính", "Đinh", "Mậu", "Kỷ", "Canh", "Tân", "Nhâm", "Quý"]
CHI = ["Tý", "Sửu", "Dần", "Mão", "Thìn", "Tỵ", "Ngọ", "Mùi", "Thân", "Dậu", "Tuất", "Hợi"]
ZODIAC_ICON = ["🐀", "🐂", "🐅", "🐇", "🐉", "🐍", "🐎", "🐐", "🐒", "🐓", "🐕", "🐖"]
WEEKDAYS_VN = ["Thứ Hai", "Thứ Ba", "Thứ Tư", "Thứ Năm", "Thứ Sáu", "Thứ Bảy", "Chủ Nhật"]
WEEKDAYS_SHORT = ["T2", "T3", "T4", "T5", "T6", "T7", "CN"]

DIR_SHORT = {
    "Đông Bắc": "ĐB", "Tây Bắc": "TB", "Tây Nam": "TN", "Đông Nam": "ĐN",
    "Chính Bắc": "B", "Chính Nam": "N", "Chính Đông": "Đ", "Chính Tây": "T",
}

DIR_ANGLE = {
    "Chính Bắc": 0, "Đông Bắc": 45, "Chính Đông": 90, "Đông Nam": 135,
    "Chính Nam": 180, "Tây Nam": 225, "Chính Tây": 270, "Tây Bắc": 315,
}

# 30 Ngũ hành Nạp Âm (chỉ số = idx60 // 2)
NAP_AM_30 = [
    "Hải Trung Kim", "Lư Trung Hỏa", "Đại Lâm Mộc", "Lộ Bàng Thổ", "Kiếm Phong Kim",
    "Sơn Đầu Hỏa", "Giản Hạ Thủy", "Thành Đầu Thổ", "Bạch Lạp Kim", "Dương Liễu Mộc",
    "Tuyền Trung Thủy", "Ốc Thượng Thổ", "Tích Lịch Hỏa", "Tùng Bách Mộc", "Trường Lưu Thủy",
    "Sa Trung Kim", "Sơn Hạ Hỏa", "Bình Địa Mộc", "Bích Thượng Thổ", "Kim Bạch Kim",
    "Phúc Đăng Hỏa", "Thiên Hà Thủy", "Đại Trạch Thổ", "Thoa Xuyến Kim", "Tang Đố Mộc",
    "Đại Khê Thủy", "Sa Trung Thổ", "Thiên Thượng Hỏa", "Thạch Lựu Mộc", "Đại Hải Thủy",
]

NAP_AM_ICON = {
    "Kim": "🪙", "Mộc": "🌿", "Thủy": "💧", "Hỏa": "🔥", "Thổ": "⛰️",
}

# 12 Thần Sát tính từ Thanh Long: (tên, là_hoàng_đạo)
TWELVE_GODS = [
    ("Thanh Long", True),
    ("Minh Đường", True),
    ("Thiên Hình", False),
    ("Chu Tước", False),
    ("Kim Quỹ", True),
    ("Bảo Quang", True),     # còn gọi Thiên Đức Hoàng Đạo
    ("Bạch Hổ", False),
    ("Ngọc Đường", True),
    ("Thiên Lao", False),
    ("Huyền Vũ", False),
    ("Tư Mệnh", True),
    ("Câu Trận", False),
]

GIO_HOANG_DAO = {
    0: [0, 1, 3, 6, 8, 9],     # Tý, Ngọ
    1: [2, 3, 5, 8, 10, 11],   # Sửu, Mùi
    2: [0, 1, 4, 5, 7, 10],    # Dần, Thân
    3: [0, 2, 3, 6, 7, 9],     # Mão, Dậu
    4: [2, 4, 5, 8, 9, 11],    # Thìn, Tuất
    5: [1, 4, 6, 7, 10, 11],   # Tỵ, Hợi
}

GIO_KHUNG = [
    "Tý (23-1h)", "Sửu (1-3h)", "Dần (3-5h)", "Mão (5-7h)",
    "Thìn (7-9h)", "Tỵ (9-11h)", "Ngọ (11-13h)", "Mùi (13-15h)",
    "Thân (15-17h)", "Dậu (17-19h)", "Tuất (19-21h)", "Hợi (21-23h)"
]

GIO_COMPACT = [
    "Tý 23-1h", "Sửu 1-3h", "Dần 3-5h", "Mão 5-7h",
    "Thìn 7-9h", "Tỵ 9-11h", "Ngọ 11-13h", "Mùi 13-15h",
    "Thân 15-17h", "Dậu 17-19h", "Tuất 19-21h", "Hợi 21-23h"
]

SOLAR_TERMS = [
    "Xuân Phân", "Thanh Minh", "Cốc Vũ", "Lập Hạ", "Tiểu Mãn", "Mang Chủng",
    "Hạ Chí", "Tiểu Thử", "Đại Thử", "Lập Thu", "Xử Thử", "Bạch Lộ",
    "Thu Phân", "Hàn Lộ", "Sương Giáng", "Lập Đông", "Tiểu Tuyết", "Đại Tuyết",
    "Đông Chí", "Tiểu Hàn", "Đại Hàn", "Lập Xuân", "Vũ Thủy", "Kinh Trập"
]

SOLAR_TERM_ICON = {
    "Xuân Phân": "🌸", "Thanh Minh": "🌱", "Cốc Vũ": "🌦️", "Lập Hạ": "☀️", "Tiểu Mãn": "🌾", "Mang Chủng": "🌾",
    "Hạ Chí": "🔥", "Tiểu Thử": "🌤️", "Đại Thử": "🌡️", "Lập Thu": "🍁", "Xử Thử": "🍃", "Bạch Lộ": "💧",
    "Thu Phân": "🍂", "Hàn Lộ": "🌫️", "Sương Giáng": "🧊", "Lập Đông": "🌬️", "Tiểu Tuyết": "🌨️", "Đại Tuyết": "❄️",
    "Đông Chí": "❄️", "Tiểu Hàn": "🧣", "Đại Hàn": "🥶", "Lập Xuân": "🌷", "Vũ Thủy": "🌧️", "Kinh Trập": "⚡",
}

TRUC_INFO = [
    ("Kiến", "Tốt xuất hành, khai trương; kỵ động thổ", 2),
    ("Trừ", "Tốt dọn dẹp, chữa bệnh, giải trừ, cưới hỏi", 10),
    ("Mãn", "Tốt cầu tài, cưới hỏi, cúng tế", 10),
    ("Bình", "Bình hòa, tốt sửa sang nhỏ", 2),
    ("Định", "Tốt ký kết, giao dịch, cưới hỏi, mua nhà", 10),
    ("Chấp", "Tốt động thổ, xây dựng, ký hợp đồng", 10),
    ("Phá", "Xấu — kỵ việc lớn, động thổ, cưới hỏi", -18),
    ("Nguy", "Xấu — thận trọng đi lại, kỵ động thổ", -18),
    ("Thành", "Rất tốt — khai trương, ký kết, động thổ, nhập trạch", 16),
    ("Thu", "Tốt thu hoạch, nạp tài, cất giữ", 2),
    ("Khai", "Rất tốt — khởi công, xuất hành, khai trương", 16),
    ("Bế", "Kỵ khai trương, xuất hành; tốt tu sửa nhỏ", -10),
]
GOOD_TRUC_IDX = {1, 2, 4, 5, 8, 10}

LUC_DIEU = [
    ("Đại An", True, 10),
    ("Lưu Niên", False, -4),
    ("Tốc Hỷ", True, 8),
    ("Xích Khẩu", False, -6),
    ("Tiểu Cát", True, 10),
    ("Không Vong", False, -10),
]

STARS_28 = [
    ("Giác", "Mộc", True), ("Cang", "Kim", False), ("Đê", "Thổ", False), ("Phòng", "Nhật", True),
    ("Tâm", "Nguyệt", False), ("Vĩ", "Hỏa", True), ("Cơ", "Thủy", True),
    ("Đẩu", "Mộc", True), ("Ngưu", "Kim", False), ("Nữ", "Thổ", False), ("Hư", "Nhật", False),
    ("Nguy", "Nguyệt", False), ("Thất", "Hỏa", True), ("Bích", "Thủy", True),
    ("Khuê", "Mộc", False), ("Lâu", "Kim", True), ("Vị", "Thổ", True), ("Mão", "Nhật", False),
    ("Tất", "Nguyệt", True), ("Chủy", "Hỏa", False), ("Sâm", "Thủy", True),
    ("Tỉnh", "Mộc", True), ("Quỷ", "Kim", False), ("Liễu", "Thổ", False), ("Tinh", "Nhật", False),
    ("Trương", "Nguyệt", True), ("Dực", "Hỏa", False), ("Chẩn", "Thủy", True),
]
STAR_28_NAMES = [s[0] for s in STARS_28]
WEEKDAY_ELEMENT = ["Nguyệt", "Hỏa", "Thủy", "Mộc", "Kim", "Thổ", "Nhật"]

HY_THAN_BY_CAN = [
    "Đông Bắc", "Tây Bắc", "Tây Nam", "Chính Nam", "Đông Nam",
    "Đông Bắc", "Tây Bắc", "Tây Nam", "Chính Nam", "Đông Nam",
]
TAI_THAN_BY_CAN = [
    "Đông Nam", "Đông Nam", "Chính Đông", "Chính Đông", "Chính Bắc",
    "Chính Nam", "Tây Nam", "Tây Nam", "Chính Tây", "Chính Tây",
]

TASK_ICONS = [
    ("Động thổ", "🏗️"),
    ("Xuất hành", "✈️"),
    ("Khai trương/Ký", "✍️"),
    ("Cưới hỏi", "💍"),
    ("Nhập trạch", "🏠"),
    ("Cầu tài", "💰"),
]


def status_glyph(st):
    if st == "Rất tốt":
        return "✓"
    if st == "Tốt":
        return "✓"
    if st == "Khá":
        return "+"
    if st == "Thường":
        return "·"
    if st == "Cân nhắc":
        return "?"
    return "×"


def moon_phase_emoji(ld):
    """Pha Mặt Trăng trực quan theo ngày Âm lịch (1..30)."""
    if ld <= 2 or ld >= 29:
        return "🌑"
    if ld <= 6:
        return "🌒"
    if ld <= 9:
        return "🌓"
    if ld <= 13:
        return "🌔"
    if ld <= 16:
        return "🌕"
    if ld <= 20:
        return "🌖"
    if ld <= 24:
        return "🌗"
    return "🌘"


def get_hac_than(idx60):
    if 45 <= idx60 <= 50:
        return "Đông Bắc"
    if 51 <= idx60 <= 55:
        return "Chính Đông"
    if idx60 >= 56 or idx60 <= 1:
        return "Đông Nam"
    if 2 <= idx60 <= 6:
        return "Chính Nam"
    if 7 <= idx60 <= 12:
        return "Tây Nam"
    if 13 <= idx60 <= 17:
        return "Chính Tây"
    if 18 <= idx60 <= 23:
        return "Tây Bắc"
    if 24 <= idx60 <= 28:
        return "Chính Bắc"
    return None


LUNAR_HOLIDAYS = {
    (1, 1): ("Mùng 1 Tết Nguyên Đán", "🧧"),
    (2, 1): ("Mùng 2 Tết Nguyên Đán", "🧧"),
    (3, 1): ("Mùng 3 Tết Nguyên Đán", "🧧"),
    (15, 1): ("Tết Nguyên Tiêu", "🏮"),
    (3, 3): ("Tết Hàn Thực", "🍡"),
    (10, 3): ("Giỗ Tổ Hùng Vương", "🇻🇳"),
    (15, 4): ("Lễ Phật Đản", "🪷"),
    (5, 5): ("Tết Đoan Ngọ", "🎋"),
    (15, 7): ("Lễ Vu Lan", "🪷"),
    (15, 8): ("Tết Trung Thu", "🥮"),
    (23, 12): ("Ông Công Ông Táo", "🐟"),
}

SOLAR_HOLIDAYS = {
    (1, 1): ("Tết Dương Lịch", "🎆"),
    (30, 4): ("Giải phóng miền Nam", "🇻🇳"),
    (1, 5): ("Quốc tế Lao động", "🎉"),
    (2, 9): ("Quốc khánh Việt Nam", "🇻🇳"),
}

TAM_NUONG_DAYS = {3, 7, 13, 18, 22, 27}
NGUYET_KY_DAYS = {5, 14, 23}
SAT_CHU_BY_MONTH = {1: 5, 2: 0, 3: 7, 4: 3, 5: 8, 6: 10, 7: 1, 8: 11, 9: 6, 10: 9, 11: 2, 12: 4}
THO_TU_BY_MONTH = {1: 10, 2: 4, 3: 11, 4: 5, 5: 0, 6: 6, 7: 1, 8: 7, 9: 2, 10: 8, 11: 3, 12: 9}
VANG_VONG_BY_MONTH = {1: 2, 2: 5, 3: 8, 4: 11, 5: 3, 6: 6, 7: 9, 8: 0, 9: 4, 10: 7, 11: 10, 12: 1}
DUONG_CONG_KY_NHAT = {
    (13, 1), (11, 2), (9, 3), (7, 4), (5, 5), (3, 6),
    (1, 7), (29, 7), (27, 8), (25, 9), (23, 10), (21, 11), (19, 12),
}

# ==============================================================================
# THUẬT TOÁN THIÊN VĂN ÂM LỊCH VIỆT NAM (UTC+7)
# ==============================================================================
def jd_from_date(dd, mm, yy):
    a = (14 - mm) // 12
    y = yy + 4800 - a
    m = mm + 12 * a - 3
    jd = dd + (153 * m + 2) // 5 + 365 * y + y // 4 - y // 100 + y // 400 - 32045
    if jd < 2299161:
        jd = dd + (153 * m + 2) // 5 + 365 * y + y // 4 - 32083
    return jd


def get_new_moon_day(k, tz=7):
    T = k / 1236.85
    T2, T3 = T * T, T * T * T
    dr = math.pi / 180
    jd1 = 2415020.75933 + 29.53058868 * k + 0.0001178 * T2 - 0.000000155 * T3
    jd1 += 0.00033 * math.sin((166.56 + 132.87 * T - 0.009173 * T2) * dr)
    M = 359.2242 + 29.10535608 * k - 0.0000333 * T2 - 0.00000347 * T3
    Mpr = 306.0253 + 385.81691806 * k + 0.0107306 * T2 + 0.00001236 * T3
    F = 21.2964 + 390.67050646 * k - 0.0016528 * T2 - 0.00000239 * T3
    C1 = (0.1734 - 0.000393 * T) * math.sin(M * dr) + 0.0021 * math.sin(2 * dr * M)
    C1 += -0.4068 * math.sin(Mpr * dr) + 0.0161 * math.sin(dr * 2 * Mpr) - 0.0004 * math.sin(dr * 3 * Mpr)
    C1 += 0.0104 * math.sin(dr * 2 * F) - 0.0051 * math.sin(dr * (M + Mpr)) - 0.0074 * math.sin(dr * (M - Mpr))
    C1 += 0.0004 * math.sin(dr * (2 * F + M)) - 0.0004 * math.sin(dr * (2 * F - M))
    C1 += -0.0006 * math.sin(dr * (2 * F + Mpr)) + 0.0010 * math.sin(dr * (2 * F - Mpr))
    C1 += 0.0005 * math.sin(dr * (2 * Mpr + M))
    deltat = (
        0.001 + 0.000839 * T + 0.0002261 * T2 - 0.00000845 * T3 - 0.000000081 * T * T3
        if T < -11
        else -0.000278 + 0.000265 * T + 0.000262 * T2
    )
    return int(jd1 + C1 - deltat + 0.5 + tz / 24.0)


def sun_longitude_deg(jdn, tz=7):
    T = (jdn - 2451545.5 - tz / 24.0) / 36525.0
    T2 = T * T
    dr = math.pi / 180
    M = 357.52910 + 35999.05030 * T - 0.0001559 * T2 - 0.00000048 * T * T2
    L0 = 280.46645 + 36000.76983 * T + 0.0003032 * T2
    DL = (1.914600 - 0.004817 * T - 0.000014 * T2) * math.sin(dr * M)
    DL += (0.019993 - 0.000101 * T) * math.sin(dr * 2 * M) + 0.000290 * math.sin(dr * 3 * M)
    return (L0 + DL) % 360.0


def get_sun_longitude_sector(jdn, tz=7):
    return int(sun_longitude_deg(jdn, tz) // 30)


def get_lunar_month_11(yy, tz=7):
    off = jd_from_date(31, 12, yy) - 2415021
    k = int(off / 29.530588853)
    nm = get_new_moon_day(k, tz)
    if get_sun_longitude_sector(nm, tz) >= 9:
        nm = get_new_moon_day(k - 1, tz)
    return nm


def get_leap_month_offset(a11, tz=7):
    k = int((a11 - 2415021.076998695) / 29.530588853 + 0.5)
    i = 1
    arc = get_sun_longitude_sector(get_new_moon_day(k + i, tz), tz)
    while True:
        last = arc
        i += 1
        arc = get_sun_longitude_sector(get_new_moon_day(k + i, tz), tz)
        if not (arc != last and i < 14):
            break
    return i - 1


def solar_to_lunar(dd, mm, yy, tz=7):
    jd = jd_from_date(dd, mm, yy)
    k = int((jd - 2415021.076998695) / 29.530588853)
    month_start = get_new_moon_day(k + 1, tz)
    if month_start > jd:
        month_start = get_new_moon_day(k, tz)
    a11 = get_lunar_month_11(yy, tz)
    b11 = a11
    if a11 >= month_start:
        lunar_year = yy
        a11 = get_lunar_month_11(yy - 1, tz)
    else:
        lunar_year = yy + 1
        b11 = get_lunar_month_11(yy + 1, tz)
    lunar_day = jd - month_start + 1
    diff = int((month_start - a11) / 29)
    lunar_leap = 0
    lunar_month = diff + 11
    if b11 - a11 > 365:
        leap_diff = get_leap_month_offset(a11, tz)
        if diff >= leap_diff:
            lunar_month = diff + 10
            if diff == leap_diff:
                lunar_leap = 1
    if lunar_month > 12:
        lunar_month -= 12
    if lunar_month >= 11 and diff < 4:
        lunar_year -= 1
    return lunar_day, lunar_month, lunar_year, lunar_leap, jd


def get_can_chi_year(ly):
    return f"{CAN[(ly + 6) % 10]} {CHI[(ly + 8) % 12]}"


def get_can_chi_month(lm, ly):
    year_can = (ly + 6) % 10
    month_can = ((year_can % 5) * 2 + 2 + (lm - 1)) % 10
    month_chi = (lm + 1) % 12
    return f"{CAN[month_can]} {CHI[month_chi]}"


def get_idx60(can_idx, chi_idx):
    return (6 * can_idx - 5 * chi_idx) % 60


def get_solar_term_for_day(jd, tz=7):
    sec_start = int(sun_longitude_deg(jd, tz) // 15)
    sec_end = int(sun_longitude_deg(jd + 1, tz) // 15)
    if sec_end != sec_start:
        return SOLAR_TERMS[sec_end % 24]
    return None


def get_truc_for_day(jd, tz=7):
    sun_mid = sun_longitude_deg(jd + 0.5, tz)
    solar_month_chi = (int(((sun_mid - 315.0) % 360.0) // 30) + 2) % 12
    day_chi = (jd + 1) % 12
    truc_idx = (day_chi - solar_month_chi) % 12
    return truc_idx, TRUC_INFO[truc_idx]


def resolve_star_28_offset(anchor_date_str, anchor_name):
    if not anchor_date_str or not anchor_name:
        return None, None
    if anchor_name not in STAR_28_NAMES:
        return None, f"Tên sao '{anchor_name}' không hợp lệ -> tắt plugin 28 sao"
    try:
        ad = datetime.strptime(anchor_date_str, "%Y-%m-%d").date()
    except ValueError:
        return None, f"Ngày mốc 28 sao '{anchor_date_str}' sai định dạng YYYY-MM-DD -> tắt plugin"
    jd = jd_from_date(ad.day, ad.month, ad.year)
    star_idx = STAR_28_NAMES.index(anchor_name)
    wd_elem = WEEKDAY_ELEMENT[jd % 7]
    if STARS_28[star_idx][1] != wd_elem:
        return None, (
            f"Mốc 28 sao mâu thuẫn: {ad} là hành {wd_elem} nhưng sao {anchor_name} thuộc hành "
            f"{STARS_28[star_idx][1]} -> tự động tắt plugin để tránh sai lệch"
        )
    return (star_idx - jd) % 28, None


STAR_28_OFFSET = None

# ==============================================================================
# ĐỘNG CƠ LỊCH VẠN NIÊN + ĐỊNH DẠNG MULTI-ROW TRỰC QUAN
# ==============================================================================
def _rate_task(is_good_god, truc_idx, fav_truc, bad_truc, hard_blockers, soft_blockers, luc_dieu_good=True):
    if hard_blockers:
        return "Tránh", hard_blockers[0]
    if truc_idx in bad_truc:
        return "Tránh", f"Trực {TRUC_INFO[truc_idx][0]}"
    if soft_blockers:
        return "Cân nhắc", soft_blockers[0]
    if is_good_god and truc_idx in fav_truc and luc_dieu_good:
        return "Rất tốt", ""
    if is_good_god and truc_idx in fav_truc:
        return "Tốt", ""
    if is_good_god or (truc_idx in fav_truc and luc_dieu_good):
        return "Khá", ""
    return "Thường", ""


def evaluate_day(d):
    ld, lm, ly, leap, jd = solar_to_lunar(d.day, d.month, d.year)
    can_idx = (jd + 9) % 10
    chi_idx = (jd + 1) % 12
    idx60 = get_idx60(can_idx, chi_idx)

    can_chi_day = f"{CAN[can_idx]} {CHI[chi_idx]}"
    can_chi_month = get_can_chi_month(lm, ly)
    can_chi_year = get_can_chi_year(ly)
    nap_am = NAP_AM_30[idx60 // 2]
    nap_am_elem = nap_am.split()[-1]

    start_chi = ((lm - 1) % 6) * 2
    god_name, is_hoang_dao = TWELVE_GODS[(chi_idx - start_chi) % 12]

    solar_term = get_solar_term_for_day(jd)
    truc_idx, (truc_name, truc_note, truc_score) = get_truc_for_day(jd)
    ld_idx = (lm + ld - 2) % 6
    luc_dieu_name, luc_dieu_good, luc_dieu_score = LUC_DIEU[ld_idx]
    star28 = STARS_28[(jd + STAR_28_OFFSET) % 28] if STAR_28_OFFSET is not None else None

    hy_than = HY_THAN_BY_CAN[can_idx]
    tai_than = TAI_THAN_BY_CAN[can_idx]
    hac_than = get_hac_than(idx60)
    hac_conflicts = []
    if hac_than:
        if hac_than == hy_than:
            hac_conflicts.append("Hỷ")
        if hac_than == tai_than:
            hac_conflicts.append("Tài")

    hd_indices = GIO_HOANG_DAO[chi_idx % 6]
    hd_set = set(hd_indices)
    gio_hoang_dao_full = [GIO_KHUNG[i] for i in hd_indices]
    gio_hac_dao = [CHI[i] for i in range(12) if i not in hd_set]
    gio_dai_cat = []
    gio_dai_cat_idx = []
    for gi in hd_indices:
        ltp_idx = (lm + ld + (gi % 6) - 2) % 6
        ltp_name, ltp_good, _ = LUC_DIEU[ltp_idx]
        if ltp_good:
            gio_dai_cat.append(f"{CHI[gi]} [{ltp_name}]")
            gio_dai_cat_idx.append(gi)

    best_hour_compact = GIO_COMPACT[gio_dai_cat_idx[0]] if gio_dai_cat_idx else GIO_COMPACT[hd_indices[0]]

    chi_xung = (chi_idx + 6) % 12
    tkdx = [f"{CAN[(can_idx + 4) % 10]} {CHI[chi_xung]}", f"{CAN[(can_idx + 6) % 10]} {CHI[chi_xung]}"]
    luc_hop = CHI[(1 - chi_idx) % 12]
    tam_hop = [CHI[(chi_idx + 4) % 12], CHI[(chi_idx + 8) % 12]]
    luc_hai = CHI[(7 - chi_idx) % 12]

    major_warnings, k_warnings, soft_warnings = [], [], []
    if leap == 0 and (ld, lm) in DUONG_CONG_KY_NHAT:
        major_warnings.append("Dương Công Kỵ Nhật (đại kỵ trăm việc)")
    if THO_TU_BY_MONTH.get(lm) == chi_idx:
        major_warnings.append("Thọ Tử (đại kỵ khởi công, cưới hỏi, xuất hành)")
    if SAT_CHU_BY_MONTH.get(lm) == chi_idx:
        major_warnings.append("Sát Chủ (kiêng động thổ, xây dựng, cưới hỏi, ký lớn)")
    if ld in TAM_NUONG_DAYS:
        k_warnings.append("Tam Nương (kiêng cưới hỏi, khởi công, xuất hành)")
    if ld in NGUYET_KY_DAYS:
        k_warnings.append("Nguyệt Kỵ (mùng 5, 14, 23 - kiêng việc lớn)")
    if VANG_VONG_BY_MONTH.get(lm) == chi_idx:
        soft_warnings.append("Vãng Vong (kỵ xuất hành, đi xa, khởi công)")

    all_blockers = [w.split(" (")[0] for w in major_warnings + k_warnings]
    vv_blocker = ["Vãng Vong"] if soft_warnings else []

    score = 50 + (18 if is_hoang_dao else -10) + truc_score + luc_dieu_score
    if leap == 0 and (ld, lm) in DUONG_CONG_KY_NHAT:
        score -= 35
    if THO_TU_BY_MONTH.get(lm) == chi_idx:
        score -= 30
    if SAT_CHU_BY_MONTH.get(lm) == chi_idx:
        score -= 28
    if ld in TAM_NUONG_DAYS:
        score -= 22
    if ld in NGUYET_KY_DAYS:
        score -= 22
    if VANG_VONG_BY_MONTH.get(lm) == chi_idx:
        score -= 10
    score = max(5, min(98, score))

    if major_warnings:
        badge, tier, tier_emoji = "⛔", "Đại Kỵ", "⛔"
        rating = f"Đại Kỵ ({score}/100)"
    elif k_warnings:
        badge, tier, tier_emoji = "⚠️", "Ngày Kỵ", "⚠️"
        rating = f"Ngày Kỵ ({score}/100)"
    elif is_hoang_dao and truc_idx in GOOD_TRUC_IDX and not soft_warnings and score >= 78:
        badge, tier, tier_emoji = "🌟", "Đại Cát", "🌟"
        rating = f"Đại Cát ({score}/100) — Hoàng Đạo + Trực {truc_name} + {luc_dieu_name}"
    elif is_hoang_dao or (score >= 62 and truc_idx in GOOD_TRUC_IDX and not soft_warnings):
        badge, tier, tier_emoji = "⭐", "Ngày Tốt", "⭐"
        tag = "Hoàng Đạo" if is_hoang_dao else f"Trực {truc_name} + {luc_dieu_name}"
        rating = f"Ngày Tốt ({score}/100) — {tag}"
    else:
        badge, tier, tier_emoji = "⚪", "Bình thường", "⚪"
        rating = f"Bình thường / Hắc Đạo ({score}/100)"

    tasks = {
        "Động thổ": _rate_task(is_hoang_dao, truc_idx, {4, 5, 8, 10}, {0, 6, 7, 11}, all_blockers, vv_blocker, luc_dieu_good),
        "Xuất hành": _rate_task(is_hoang_dao, truc_idx, {0, 4, 8, 10}, {6, 7, 11}, all_blockers, vv_blocker, luc_dieu_good),
        "Khai trương/Ký": _rate_task(is_hoang_dao, truc_idx, {0, 2, 4, 5, 8, 10}, {6, 7, 11}, all_blockers, [], luc_dieu_good),
        "Cưới hỏi": _rate_task(is_hoang_dao, truc_idx, {1, 2, 4, 8, 10}, {6, 7, 11}, all_blockers, [], luc_dieu_good),
        "Nhập trạch": _rate_task(is_hoang_dao, truc_idx, {2, 4, 8, 10}, {6, 7, 11}, all_blockers, vv_blocker, luc_dieu_good),
        "Cầu tài": _rate_task(is_hoang_dao, truc_idx, {2, 4, 8, 9, 10}, {6, 7}, all_blockers, [], luc_dieu_good),
    }

    holidays, holiday_icon, custom_hits = [], None, []
    if leap == 0 and (ld, lm) in LUNAR_HOLIDAYS:
        h_name, h_ico = LUNAR_HOLIDAYS[(ld, lm)]
        holidays.append(h_name)
        holiday_icon = h_ico
    if leap == 0 and (ld, lm) in CUSTOM_LUNAR_EVENTS:
        custom_hits.append(CUSTOM_LUNAR_EVENTS[(ld, lm)])
        holidays.append(CUSTOM_LUNAR_EVENTS[(ld, lm)])
        holiday_icon = "🕯️"

    tomorrow = d + timedelta(days=1)
    tld, tlm, _, tleap, _ = solar_to_lunar(tomorrow.day, tomorrow.month, tomorrow.year)
    if tld == 1 and tlm == 1 and tleap == 0:
        holidays.append("Tất Niên / Giao Thừa")
        holiday_icon = holiday_icon or "🎆"

    if (d.day, d.month) in SOLAR_HOLIDAYS:
        h_name, h_ico = SOLAR_HOLIDAYS[(d.day, d.month)]
        holidays.append(h_name)
        holiday_icon = holiday_icon or h_ico
    if (d.day, d.month) in CUSTOM_SOLAR_EVENTS:
        custom_hits.append(CUSTOM_SOLAR_EVENTS[(d.day, d.month)])
        holidays.append(CUSTOM_SOLAR_EVENTS[(d.day, d.month)])
        holiday_icon = "🕯️"

    return {
        "date": d, "tomorrow": tomorrow, "weekday": WEEKDAYS_VN[d.weekday()],
        "ld": ld, "lm": lm, "ly": ly, "leap": leap, "jd": jd,
        "can_idx": can_idx, "chi_idx": chi_idx, "idx60": idx60,
        "zodiac": ZODIAC_ICON[chi_idx],
        "moon": moon_phase_emoji(ld),
        "can_chi_day": can_chi_day, "can_chi_month": can_chi_month, "can_chi_year": can_chi_year,
        "nap_am": nap_am, "nap_am_elem": nap_am_elem, "nap_am_icon": NAP_AM_ICON.get(nap_am_elem, "☯️"),
        "god_name": god_name, "is_hoang_dao": is_hoang_dao,
        "solar_term": solar_term, "term_icon": SOLAR_TERM_ICON.get(solar_term, "🌿") if solar_term else None,
        "truc_idx": truc_idx, "truc_name": truc_name, "truc_note": truc_note,
        "luc_dieu_name": luc_dieu_name, "luc_dieu_good": luc_dieu_good, "star28": star28,
        "hy_than": hy_than, "tai_than": tai_than, "hac_than": hac_than, "hac_conflicts": hac_conflicts,
        "gio_hoang_dao_full": gio_hoang_dao_full, "gio_hac_dao": gio_hac_dao,
        "gio_dai_cat": gio_dai_cat, "best_hour_compact": best_hour_compact,
        "chi_xung_idx": chi_xung, "chi_xung": CHI[chi_xung],
        "tkdx": tkdx, "luc_hop": luc_hop, "tam_hop": tam_hop, "luc_hai": luc_hai,
        "major_warnings": major_warnings, "k_warnings": k_warnings, "soft_warnings": soft_warnings,
        "all_blockers": all_blockers,
        "score": score, "badge": badge, "tier": tier, "tier_emoji": tier_emoji, "rating": rating,
        "tasks": tasks, "holidays": holidays, "holiday_icon": holiday_icon, "custom_hits": custom_hits,
    }


def _fmt_task_pair(t1, r1, t2, r2):
    def one(name, res):
        st, why = res
        return f"{name}: {st} ({why})" if why else f"{name}: {st}"
    return f"• {one(t1, r1)} | {one(t2, r2)}"


def build_full_description(info):
    desc = [
        f"{info['moon']} {info['weekday']}, {info['date'].strftime('%d/%m/%Y')} DL | {info['ld']}/{info['lm']}{'N' if info['leap'] else ''}/{info['ly']} ÂL",
        f"{info['zodiac']} Can Chi: {info['can_chi_day']} · Tháng {info['can_chi_month']} · Năm {info['can_chi_year']}",
        f"{info['nap_am_icon']} Nạp âm: {info['nap_am']} | Lục diệu: {info['luc_dieu_name']} ({'Tốt' if info['luc_dieu_good'] else 'Xấu'})",
        f"{'✨' if info['is_hoang_dao'] else '🌑'} Thần sát: {info['god_name']} ({'Hoàng Đạo' if info['is_hoang_dao'] else 'Hắc Đạo'})",
        f"📌 Trực {info['truc_name']}: {info['truc_note']}",
        f"🏷️ Đánh giá: {info['tier_emoji']} {info['rating']}",
    ]
    if info["star28"]:
        s_name, s_elem, s_good = info["star28"]
        desc.append(f"🔭 Sao 28 tú: {s_name} ({s_elem} — {'Cát' if s_good else 'Hung'})")
    if info["solar_term"]:
        desc.append(f"{info['term_icon']} Tiết khí: {info['solar_term']}")
    if info["holidays"]:
        desc.append(f"{info['holiday_icon'] or '🎉'} Lễ/Sự kiện: {' | '.join(info['holidays'])}")

    hac_str = f"Tránh (Hạc Thần): {info['hac_than']}" if info["hac_than"] else "Hạc Thần: Tại thiên (không phạm hướng xấu)"
    if info["hac_conflicts"]:
        hac_str += f" [trùng {'/'.join(info['hac_conflicts'])}]"
    desc.extend([
        "",
        "🧭 HƯỚNG XUẤT HÀNH",
        f"• 💞 Hỷ Thần: {info['hy_than']} | 💰 Tài Thần: {info['tai_than']}",
        f"• 🚫 {hac_str}",
        "",
        "⏰ GIỜ TỐT",
    ])
    if info["gio_dai_cat"]:
        desc.append(f"• 🌟 Đẹp nhất (HĐ + Lý Thuần Phong): {', '.join(info['gio_dai_cat'])}")
    desc.append(f"• ✅ Hoàng Đạo: {', '.join(info['gio_hoang_dao_full'])}")
    if SHOW_HAC_DAO_HOURS:
        desc.append(f"• ⛔ Hắc Đạo: {', '.join(info['gio_hac_dao'])}")

    t = info["tasks"]
    desc.extend([
        "",
        "📋 ĐÁNH GIÁ 6 VIỆC LỚN",
        _fmt_task_pair("🏗️ Động thổ", t["Động thổ"], "✈️ Xuất hành", t["Xuất hành"]),
        _fmt_task_pair("✍️ Khai trương/Ký", t["Khai trương/Ký"], "💍 Cưới hỏi", t["Cưới hỏi"]),
        _fmt_task_pair("🏠 Nhập trạch", t["Nhập trạch"], "💰 Cầu tài", t["Cầu tài"]),
        "",
        "👥 TUỔI HỢP / XUNG",
        f"• ⚡ Xung: {info['chi_xung']} ({', '.join(info['tkdx'])}) | Hại: {info['luc_hai']}",
        f"• 🤝 Hợp: Lục hợp {info['luc_hop']} · Tam hợp {', '.join(info['tam_hop'])}",
    ])

    warns = info["major_warnings"] + info["k_warnings"] + info["soft_warnings"]
    if warns:
        desc.extend(["", "⚠️ LƯU Ý / KIÊNG KỴ"])
        desc.extend(f"• {w}" for w in warns)

    return "\n".join(desc)


def format_grid_events(info, mode="full"):
    """
    Trả về danh sách tuple (uid_suffix, summary, description, categories) hiển thị trực tiếp trên lưới iPhone Calendar.
    Dùng ký hiệu ① ② ③ ở đầu SUMMARY để giữ thứ tự xếp chồng gọn gàng từ trên xuống.
    """
    leap_txt = "N" if info["leap"] else ""
    date_lbl = f"{info['ld']}/{info['lm']}{leap_txt}"
    full_desc = build_full_description(info)
    cat_base = info["tier"] if not info["holidays"] else f"{info['tier']},Lễ Tết"

    # Dòng ①: Số ÂL + Pha trăng / Lễ / Con giáp + Cấp độ + Can Chi + Điểm
    lead_ico = info["holiday_icon"] or info["moon"]
    tier_sym = "" if info["tier"] == "Bình thường" else f" {info['badge']}"
    if info["custom_hits"]:
        s1_core = f"{date_lbl} {lead_ico}{tier_sym} {info['custom_hits'][0]}"
    elif info["holidays"]:
        s1_core = f"{date_lbl} {lead_ico}{tier_sym} {info['holidays'][0]}"
    elif info["solar_term"]:
        s1_core = f"{date_lbl} {lead_ico}{tier_sym} {info['term_icon']}{info['solar_term']} ({info['score']}đ)"
    else:
        s1_core = f"{date_lbl} {info['zodiac']}{tier_sym} {info['can_chi_day']} · {info['score']}đ"

    if mode == "compact":
        # 1 dòng duy nhất cho người thích lịch siêu gọn
        dir_h = DIR_SHORT[info["hy_than"]]
        dir_t = DIR_SHORT[info["tai_than"]]
        return [("", f"{s1_core} · 🧭{dir_h}/{dir_t}", full_desc, cat_base)]

    # Dòng ②: Đánh giá nhanh 6 việc lớn (hoặc lý do ngày kỵ)
    if info["all_blockers"]:
        blk = ", ".join(info["all_blockers"][:2])
        s2_core = f"🚫 {blk} · ×6 việc"
    elif info["truc_idx"] in {6, 7}:
        s2_core = f"Trực {info['truc_name']} · ×Việc lớn · {info['god_name']}"
    else:
        chips = "".join(f"{ico}{status_glyph(info['tasks'][name][0])}" for name, ico in TASK_ICONS)
        s2_core = f"{chips}"

    # Dòng ③: Hướng xuất hành (Hỷ/Tài/cảnh báo Hạc) + Giờ đẹp nhất
    hy_s = DIR_SHORT[info["hy_than"]]
    tai_s = DIR_SHORT[info["tai_than"]]
    hac_flag = f" 🚫{DIR_SHORT[info['hac_than']]}" if info["hac_conflicts"] else ""
    s3_core = f"🧭H:{hy_s} T:{tai_s}{hac_flag} ⏰{info['best_hour_compact']}"

    if mode == "balanced":
        # 2 dòng gọn: ① Ngày/Điểm | ② Việc + Hướng/Giờ
        brief = f"Mở dòng ① cùng ngày để xem chi tiết đầy đủ ({info['can_chi_day']}, Nạp âm {info['nap_am']})."
        return [
            ("", f"① {s1_core}", full_desc, cat_base),
            ("-r2", f"② {s2_core} | 🧭{hy_s}/{tai_s}", brief, cat_base),
        ]

    # mode == "full" (mặc định): 3 dòng xếp chồng nhìn đủ toàn bộ ngay trên bảng lịch
    brief_r2 = f"Đánh giá 6 việc lớn ngày {info['date'].strftime('%d/%m/%Y')} ({info['ld']}/{info['lm']} ÂL) — chạm dòng ① để xem đủ."
    brief_r3 = f"Hướng Hỷ {info['hy_than']} · Tài {info['tai_than']} · Giờ tốt: {', '.join(info['gio_hoang_dao_full'])}"
    return [
        ("", f"① {s1_core}", full_desc, cat_base),
        ("-r2", f"② {s2_core}", brief_r2, cat_base),
        ("-r3", f"③ {s3_core}", brief_r3, cat_base),
    ]


# ==============================================================================
# TỰ KIỂM – TỰ SỬA – GẬP DÒNG UTF-8 AN TOÀN CHO EMOJI (GRAPHEME-SAFE)
# ==============================================================================
CTRL_CHAR_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]")


def iter_graphemes(text):
    """Tách chuỗi thành cụm ký tự hiển thị để không bao giờ gập dòng đứt giữa emoji (VS16/ZWJ/skin-tone)."""
    if not text:
        return []
    clusters = []
    i, n = 0, len(text)
    while i < n:
        ch = text[i]
        cur = ch
        i += 1
        while i < n:
            nxt = text[i]
            cp = ord(nxt)
            if (
                nxt in ("\ufe0f", "\ufe0e", "\u200d", "\u20e3")
                or unicodedata.combining(nxt)
                or 0x1F3FB <= cp <= 0x1F3FF
                or 0xE0020 <= cp <= 0xE007F
            ):
                cur += nxt
                i += 1
                if nxt == "\u200d" and i < n:
                    cur += text[i]
                    i += 1
            elif (0x1F1E6 <= ord(cur[-1]) <= 0x1F1FF) and (0x1F1E6 <= cp <= 0x1F1FF) and len(cur) == 1:
                # Cặp ký tự cờ quốc gia (regional indicator, ví dụ 🇻🇳)
                cur += nxt
                i += 1
            else:
                break
        clusters.append(cur)
    return clusters


def sanitize_config(custom_lunar, custom_solar, mode):
    fixed_lunar, fixed_solar, notes = {}, {}, []
    for src, dst, max_day, label in [
        (custom_lunar, fixed_lunar, 30, "CUSTOM_LUNAR_EVENTS"),
        (custom_solar, fixed_solar, 31, "CUSTOM_SOLAR_EVENTS"),
    ]:
        if not isinstance(src, dict):
            notes.append(f"{label} không phải dict -> đặt rỗng")
            continue
        for k, v in src.items():
            if (
                isinstance(k, tuple) and len(k) == 2
                and all(isinstance(x, int) for x in k)
                and 1 <= k[0] <= max_day and 1 <= k[1] <= 12
                and isinstance(v, str) and v.strip()
            ):
                dst[k] = CTRL_CHAR_RE.sub("", v.strip())
            else:
                notes.append(f"Bỏ qua mục lỗi trong {label}: {k!r}: {v!r}")
    if mode not in ("compact", "balanced", "full"):
        notes.append(f"mode '{mode}' không hợp lệ -> tự chuyển về 'full'")
        mode = "full"
    return fixed_lunar, fixed_solar, mode, notes


def ics_escape(text):
    text = CTRL_CHAR_RE.sub("", text)
    return (
        text.replace("\\", "\\\\")
        .replace(";", "\\;")
        .replace(",", "\\,")
        .replace("\r\n", "\\n")
        .replace("\r", "\\n")
        .replace("\n", "\\n")
    )


def ics_fold_line(line, max_octets=75):
    if len(line.encode("utf-8")) <= max_octets:
        return line
    chunks, cur = [], ""
    for g in iter_graphemes(line):
        if cur and len((cur + g).encode("utf-8")) > max_octets:
            chunks.append(cur)
            cur = " " + g
        else:
            cur += g
    if cur:
        chunks.append(cur)
    return "\r\n".join(chunks)


def auto_repair_ics_bytes(raw_bytes):
    text = raw_bytes.decode("utf-8", errors="replace").lstrip("\ufeff")
    text = CTRL_CHAR_RE.sub("", text.replace("\r\n", "\n").replace("\r", "\n"))
    unfolded = []
    for line in text.split("\n"):
        if not line:
            continue
        if line.startswith(" ") and unfolded:
            unfolded[-1] += line[1:]
        else:
            unfolded.append(line)
    return ("\r\n".join(ics_fold_line(l, 75) for l in unfolded) + "\r\n").encode("utf-8")


def rows_per_day_for_mode(mode):
    return {"compact": 1, "balanced": 2, "full": 3}[mode]


def build_ics_to_path(years, out_path, mode="full"):
    dtstamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    cal_title = f"{CALENDAR_NAME} ({years[0]}–{years[-1]})"
    cal_desc = (
        f"Lịch Âm & Lịch Vạn Niên VN v{VERSION} (UTC+7, chế độ {mode}): "
        "① Số Âm lịch, con giáp/pha trăng, Can Chi, điểm | "
        "② 6 việc lớn (🏗️ Động thổ · ✈️ Xuất hành · ✍️ Khai trương/Ký · 💍 Cưới hỏi · 🏠 Nhập trạch · 💰 Cầu tài; ✓ Tốt, + Khá, × Tránh) | "
        "③ Hướng Hỷ/Tài/Hạc Thần & Giờ đẹp Lý Thuần Phong."
    )
    raw_lines = [
        "BEGIN:VCALENDAR",
        "VERSION:2.0",
        f"PRODID:-//Lich Am Viet Nam Pro//v{VERSION}//VN",
        "CALSCALE:GREGORIAN",
        "METHOD:PUBLISH",
        f"NAME:{ics_escape(cal_title)}",
        f"X-WR-CALNAME:{ics_escape(cal_title)}",
        f"X-WR-CALDESC:{ics_escape(cal_desc)}",
        "X-WR-TIMEZONE:Asia/Ho_Chi_Minh",
        f"COLOR:{CALENDAR_COLOR}",
        "REFRESH-INTERVAL;VALUE=DURATION:P1W",
        "X-PUBLISHED-TTL:P1W",
    ]

    infos, tier_counts = [], Counter()
    total_events = 0
    for y in years:
        d = date(y, 1, 1)
        end = date(y, 12, 31)
        while d <= end:
            info = evaluate_day(d)
            infos.append(info)
            tier_counts[info["tier"]] += 1
            dt_start = d.strftime("%Y%m%d")
            dt_end = info["tomorrow"].strftime("%Y%m%d")

            grid_rows = format_grid_events(info, mode=mode)
            for idx, (uid_suf, summary, desc, cat) in enumerate(grid_rows):
                total_events += 1
                raw_lines.extend([
                    "BEGIN:VEVENT",
                    f"UID:licham-vn-{dt_start}{uid_suf}@local",
                    f"DTSTAMP:{dtstamp}",
                    f"DTSTART;VALUE=DATE:{dt_start}",
                    f"DTEND;VALUE=DATE:{dt_end}",
                    f"SUMMARY:{ics_escape(summary)}",
                    f"DESCRIPTION:{ics_escape(desc)}",
                    f"CATEGORIES:{ics_escape(cat)}",
                    "STATUS:CONFIRMED",
                    "TRANSP:TRANSPARENT",
                ])
                if idx == 0 and info["custom_hits"] and ENABLE_CUSTOM_REMINDER:
                    total_hours = max(1, REMINDER_DAYS_BEFORE * 24 - REMINDER_HOUR)
                    raw_lines.extend([
                        "BEGIN:VALARM",
                        "ACTION:DISPLAY",
                        f"DESCRIPTION:{ics_escape('Nhắc lịch gia đình: ' + ', '.join(info['custom_hits']))}",
                        f"TRIGGER:-PT{total_hours}H",
                        "END:VALARM",
                    ])
                raw_lines.append("END:VEVENT")
            d = info["tomorrow"]

    raw_lines.append("END:VCALENDAR")
    content = ("\r\n".join(ics_fold_line(line) for line in raw_lines) + "\r\n").encode("utf-8")
    with open(out_path, "wb") as f:
        f.write(content)
    return infos, tier_counts, total_events


def verify_ics_roundtrip(ics_path, years, expected_events, mode="full"):
    raw = open(ics_path, "rb").read()
    text = raw.decode("utf-8")
    assert "\r\n" in text and "\n" not in text.replace("\r\n", ""), "Không phải CRLF thuần"
    assert not CTRL_CHAR_RE.search(text.replace("\r\n", "")), "Phát hiện ký tự điều khiển"
    assert text.startswith("BEGIN:VCALENDAR\r\n") and text.endswith("END:VCALENDAR\r\n")

    lines = text.split("\r\n")[:-1]
    max_octets = max(len(l.encode("utf-8")) for l in lines)
    assert max_octets <= 75, f"Dòng vượt 75 bytes: {max_octets}"
    # Đảm bảo không có dòng gập nào bắt đầu bằng VS16 / ZWJ / dấu tổ hợp bị đứt khỏi emoji
    for l in lines:
        if l.startswith(" ") and len(l) > 1:
            first = l[1]
            assert first not in ("\ufe0f", "\ufe0e", "\u200d", "\u20e3") and not unicodedata.combining(first), (
                f"Emoji/dấu bị cắt giữa dòng gập: {l!r}"
            )

    unfolded = text.replace("\r\n ", "").split("\r\n")
    events, cur, in_alarm = [], None, False
    for line in unfolded:
        if line == "BEGIN:VEVENT":
            cur = {"valarm": 0}
        elif line == "END:VEVENT":
            assert cur is not None
            events.append(cur)
            cur = None
        elif line == "BEGIN:VALARM":
            in_alarm = True
        elif line == "END:VALARM":
            in_alarm = False
            if cur is not None:
                cur["valarm"] += 1
        elif cur is not None and not in_alarm and ":" in line:
            k, v = line.split(":", 1)
            cur[k.split(";", 1)[0]] = v

    assert len(events) == expected_events, f"Số VEVENT sai: {len(events)} vs {expected_events}"
    assert len({e["UID"] for e in events}) == expected_events, "Trùng UID"
    assert any(l == "REFRESH-INTERVAL;VALUE=DURATION:P1W" for l in unfolded)
    assert any(l == "X-PUBLISHED-TTL:P1W" for l in unfolded)

    rpd = rows_per_day_for_mode(mode)
    by_day = {}
    for ev in events:
        assert ev.get("TRANSP") == "TRANSPARENT" and ev.get("STATUS") == "CONFIRMED"
        assert ev.get("SUMMARY") and ev.get("DESCRIPTION")
        dt_s = datetime.strptime(ev["DTSTART"], "%Y%m%d").date()
        dt_e = datetime.strptime(ev["DTEND"], "%Y%m%d").date()
        assert dt_e == dt_s + timedelta(days=1)
        by_day.setdefault(dt_s, []).append(ev)

    expected_d = date(years[0], 1, 1)
    end_d = date(years[-1], 12, 31)
    while expected_d <= end_d:
        day_evs = by_day.get(expected_d, [])
        assert len(day_evs) == rpd, f"Ngày {expected_d} thiếu/thừa dòng: {len(day_evs)} vs {rpd}"
        if rpd > 1:
            summaries = [e["SUMMARY"] for e in day_evs]
            assert summaries == sorted(summaries), f"Thứ tự ① ② ③ không chuẩn tại {expected_d}: {summaries}"
            assert summaries[0].startswith("①") and summaries[1].startswith("②")
            if rpd == 3:
                assert summaries[2].startswith("③")
        expected_d += timedelta(days=1)

    return {"events_parsed": len(events), "days_covered": len(by_day), "max_line_bytes": max_octets, "file_bytes": len(raw)}


def run_invariants_and_semantic_tests(infos):
    prev, seen_full, month_lengths, cur_len = None, False, [], 0
    dong_chi_ok, tet_list, leap_months, giao_thua_ok = 0, [], [], 0

    for info in infos:
        ld, lm, ly, leap, jd = info["ld"], info["lm"], info["ly"], info["leap"], info["jd"]
        s0, s1 = get_sun_longitude_sector(jd), get_sun_longitude_sector(jd + 1)
        if s0 != s1:
            if s1 == 9:
                assert lm == 11 and leap == 0
                dong_chi_ok += 1
            assert leap == 0
        if ld == 1:
            if seen_full:
                month_lengths.append(cur_len)
            seen_full, cur_len = True, 1
            if lm == 1 and leap == 0:
                tet_list.append((info["date"].isoformat(), info["can_chi_year"]))
            if leap == 1:
                leap_months.append((info["date"].isoformat(), f"{lm}N/{ly}"))
        else:
            if prev is not None:
                assert ld == prev[0] + 1 and (lm, ly, leap) == prev[1:]
            cur_len += 1
        prev = (ld, lm, ly, leap)
        if "Tất Niên / Giao Thừa" in info["holidays"]:
            giao_thua_ok += 1

        assert len(info["gio_hoang_dao_full"]) == 6 and len(info["gio_hac_dao"]) == 6
        assert info["hy_than"] and info["tai_than"] and 5 <= info["score"] <= 98
        if info["major_warnings"] or info["k_warnings"]:
            assert info["tier"] in ("Đại Kỵ", "Ngày Kỵ")
            assert all(st == "Tránh" for st, _ in info["tasks"].values())

    assert all(ml in (29, 30) for ml in month_lengths)
    assert giao_thua_ok == len(tet_list)
    assert sum(1 for i in range(60) if get_hac_than(i) is not None) == 44
    assert sum(1 for i in range(60) if get_hac_than(i) is None) == 16
    assert len(DUONG_CONG_KY_NHAT) == 13
    assert len(set(SAT_CHU_BY_MONTH.values())) == 12
    assert len(set(THO_TU_BY_MONTH.values())) == 12
    assert len(set(VANG_VONG_BY_MONTH.values())) == 12

    # Đối chiếu mốc Tết VN (UTC+7)
    assert solar_to_lunar(17, 2, 2026)[:4] == (1, 1, 2026, 0)
    assert solar_to_lunar(6, 2, 2027)[:4] == (1, 1, 2027, 0)
    assert solar_to_lunar(2, 2, 2030)[:4] == (1, 1, 2030, 0)  # VN khác TQ (3/2)
    assert solar_to_lunar(23, 6, 2028)[:4] == (1, 5, 2028, 1)

    return {
        "full_months_checked": len(month_lengths),
        "dong_chi_ok": dong_chi_ok,
        "giao_thua_ok": giao_thua_ok,
        "tet_dates": tet_list,
        "leap_months": leap_months,
    }


def atomic_build_and_verify(years, out_path, mode="full"):
    out_dir = os.path.dirname(os.path.abspath(out_path)) or "."
    fd, tmp_path = tempfile.mkstemp(prefix=".licham_tmp_", suffix=".ics", dir=out_dir)
    os.close(fd)
    repaired = False
    try:
        infos, tier_counts, total_events = build_ics_to_path(years, tmp_path, mode=mode)
        inv_report = run_invariants_and_semantic_tests(infos)
        try:
            rt_report = verify_ics_roundtrip(tmp_path, years, total_events, mode=mode)
        except AssertionError:
            fixed = auto_repair_ics_bytes(open(tmp_path, "rb").read())
            with open(tmp_path, "wb") as f:
                f.write(fixed)
            rt_report = verify_ics_roundtrip(tmp_path, years, total_events, mode=mode)
            repaired = True
        os.replace(tmp_path, out_path)
        return infos, tier_counts, inv_report, rt_report, repaired
    finally:
        if os.path.exists(tmp_path):
            os.remove(tmp_path)


# ==============================================================================
# WEB APP VISUAL "LỊCH VẠN NIÊN BLOCK" (index.html — SỐ ÂL DƯỚI DL + SVG + ICON)
# ==============================================================================
def build_web_html(infos, years, out_html):
    """Tạo 1 file HTML tĩnh tự chủ hoàn toàn (GitHub Pages / iPhone Safari 'Thêm vào MH chính')."""
    payload = {}
    for inf in infos:
        iso = inf["date"].isoformat()
        payload[iso] = {
            "ld": inf["ld"], "lm": inf["lm"], "ly": inf["ly"], "lp": inf["leap"],
            "wd": inf["weekday"], "z": inf["zodiac"], "m": inf["moon"],
            "ccd": inf["can_chi_day"], "ccm": inf["can_chi_month"], "ccy": inf["can_chi_year"],
            "na": inf["nap_am"], "nai": inf["nap_am_icon"],
            "g": inf["god_name"], "hd": 1 if inf["is_hoang_dao"] else 0,
            "tr": inf["truc_name"], "trn": inf["truc_note"],
            "lu": inf["luc_dieu_name"], "lug": 1 if inf["luc_dieu_good"] else 0,
            "st": inf["solar_term"] or "", "sti": inf["term_icon"] or "",
            "hy": inf["hy_than"], "hya": DIR_ANGLE[inf["hy_than"]],
            "ta": inf["tai_than"], "taa": DIR_ANGLE[inf["tai_than"]],
            "ha": inf["hac_than"] or "", "haa": DIR_ANGLE[inf["hac_than"]] if inf["hac_than"] else -1,
            "hcf": inf["hac_conflicts"],
            "gh": inf["gio_hoang_dao_full"], "gb": inf["best_hour_compact"], "gdc": inf["gio_dai_cat"],
            "ghac": inf["gio_hac_dao"],
            "sc": inf["score"], "ti": inf["tier"], "te": inf["tier_emoji"],
            "tk": {k: [v[0], v[1]] for k, v in inf["tasks"].items()},
            "cx": inf["chi_xung"], "tkdx": inf["tkdx"], "lh": inf["luc_hop"], "th": inf["tam_hop"], "lha": inf["luc_hai"],
            "w": inf["major_warnings"] + inf["k_warnings"] + inf["soft_warnings"],
            "hol": inf["holidays"], "hico": inf["holiday_icon"] or "",
            "s28": f"{inf['star28'][0]} ({inf['star28'][1]} — {'Cát' if inf['star28'][2] else 'Hung'})" if inf["star28"] else "",
        }
    data_json = json.dumps(payload, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")

    html_doc = f"""<!doctype html>
<html lang="vi">
<head>
<meta charset="utf-8"/>
<meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover"/>
<meta name="apple-mobile-web-app-capable" content="yes"/>
<meta name="apple-mobile-web-app-title" content="Lịch Vạn Niên"/>
<meta name="theme-color" content="#991B1B"/>
<title>Lịch Âm & Vạn Niên Việt Nam ({years[0]}–{years[-1]})</title>
<style>
:root{{--bg:#FAF5EC;--card:#FFFFFF;--ink:#1F2937;--muted:#6B7280;--red:#991B1B;--gold:#D97706;--ok:#059669;--bad:#DC2626;--line:#E7DFD2;--soft:#F5EFE4}}
@media(prefers-color-scheme:dark){{:root{{--bg:#121212;--card:#1C1C1E;--ink:#F3F4F6;--muted:#9CA3AF;--red:#DC2626;--gold:#F59E0B;--ok:#34D399;--bad:#F87171;--line:#2D2D30;--soft:#252528}}}}
*{{box-sizing:border-box}}
body{{margin:0;font-family:-apple-system,BlinkMacSystemFont,"SF Pro Text",system-ui,sans-serif;background:var(--bg);color:var(--ink);padding-bottom:28px}}
.top{{background:linear-gradient(135deg,#7F1D1D,#B91C1C 62%,#D97706);color:#fff;padding:16px 16px 18px;box-shadow:0 4px 16px rgba(0,0,0,.18)}}
.top-bar{{max-width:960px;margin:0 auto;display:flex;align-items:center;justify-content:space-between;gap:8px;flex-wrap:wrap}}
.brand{{font-weight:800;font-size:18px;letter-spacing:.2px}}
.btn-row{{display:flex;gap:6px;align-items:center}}
button,select,input{{font:inherit}}
.btn{{border:1px solid rgba(255,255,255,.35);background:rgba(255,255,255,.15);color:#fff;padding:6px 11px;border-radius:10px;cursor:pointer;font-size:13px;font-weight:600}}
.btn:hover{{background:rgba(255,255,255,.28)}}
.wrap{{max-width:960px;margin:-8px auto 0;padding:0 12px;display:grid;grid-template-columns:1fr;gap:14px}}
@media(min-width:860px){{.wrap{{grid-template-columns:1.18fr .95fr;align-items:start}}}}
.card{{background:var(--card);border:1px solid var(--line);border-radius:18px;box-shadow:0 4px 18px rgba(0,0,0,.05);overflow:hidden}}
.cal-head{{display:flex;align-items:center;justify-content:space-between;padding:12px 14px;border-bottom:1px solid var(--line);gap:8px}}
.cal-title{{font-size:17px;font-weight:800}}
.cal-nav{{display:flex;gap:6px;align-items:center}}
.nav-btn{{background:var(--soft);border:1px solid var(--line);color:var(--ink);border-radius:9px;padding:5px 10px;cursor:pointer;font-weight:700}}
.wd-row{{display:grid;grid-template-columns:repeat(7,1fr);text-align:center;font-size:11px;font-weight:700;color:var(--muted);padding:8px 6px 4px}}
.grid{{display:grid;grid-template-columns:repeat(7,1fr);gap:4px;padding:0 6px 10px}}
.cell{{border:1px solid var(--line);border-radius:12px;padding:5px 3px 6px;text-align:center;cursor:pointer;min-height:66px;display:flex;flex-direction:column;justify-content:space-between;background:var(--card);transition:transform .08s,border-color .12s;position:relative}}
.cell:active{{transform:scale(.96)}}
.cell.blank{{border:none;background:transparent;cursor:default}}
.cell.sel{{border:2px solid var(--gold);box-shadow:0 0 0 2px rgba(217,119,6,.22)}}
.cell.today .sd{{background:var(--red);color:#fff;border-radius:99px;padding:1px 6px}}
.cell.sun .sd{{color:var(--red)}}
.cell.today.sun .sd{{color:#fff}}
.sd{{font-size:15px;font-weight:800;line-height:1.2;align-self:center}}
.ld{{font-size:10.5px;color:var(--muted);font-weight:600;margin-top:1px}}
.ld.m1{{color:var(--red);font-weight:800}}
.cell-meta{{font-size:10px;line-height:1.1;margin-top:2px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}}
.dot{{position:absolute;top:4px;right:4px;width:6px;height:6px;border-radius:50%}}
.dot.d-dc{{background:#F59E0B}} .dot.d-t{{background:#10B981}} .dot.d-k{{background:#F97316}} .dot.d-dk{{background:#DC2626}}
.legend{{display:flex;gap:10px;flex-wrap:wrap;padding:0 12px 12px;font-size:11px;color:var(--muted)}}
.block-top{{background:linear-gradient(160deg,#991B1B,#7F1D1D);color:#FFFBEB;padding:16px;text-align:center;position:relative}}
.block-m{{font-size:13px;font-weight:700;opacity:.92;text-transform:uppercase;letter-spacing:.8px}}
.block-d{{font-size:66px;font-weight:900;line-height:1;margin:4px 0}}
.block-wd{{font-size:15px;font-weight:700}}
.block-hol{{margin-top:8px;display:inline-block;background:rgba(255,255,255,.18);padding:4px 10px;border-radius:99px;font-size:12px;font-weight:700}}
.lunar-strip{{display:flex;align-items:center;justify-content:space-around;gap:8px;padding:12px;background:var(--soft);border-bottom:1px solid var(--line)}}
.lunar-big{{font-size:28px;font-weight:900;color:var(--red);line-height:1.05}}
.sec{{padding:12px 14px;border-bottom:1px solid var(--line)}}
.sec:last-child{{border-bottom:none}}
.sec-t{{font-size:12px;font-weight:800;text-transform:uppercase;letter-spacing:.5px;color:var(--muted);margin-bottom:8px}}
.pill{{display:inline-flex;align-items:center;gap:4px;padding:4px 9px;border-radius:99px;font-size:12px;font-weight:700;background:var(--soft);margin:2px 3px 2px 0}}
.pill.ok{{background:rgba(5,150,105,.14);color:var(--ok)}} .pill.bad{{background:rgba(220,38,38,.14);color:var(--bad)}} .pill.gold{{background:rgba(217,119,6,.18);color:var(--gold)}}
.tasks{{display:grid;grid-template-columns:1fr 1fr;gap:6px}}
.task{{border:1px solid var(--line);border-radius:11px;padding:7px 9px;font-size:12.5px;display:flex;justify-content:space-between;align-items:center;gap:4px}}
.task b{{font-weight:700}}
.st-ok{{color:var(--ok);font-weight:800}} .st-mid{{color:var(--gold);font-weight:700}} .st-bad{{color:var(--bad);font-weight:800}}
.compass-wrap{{display:flex;align-items:center;gap:14px}}
.hours-grid{{display:flex;flex-wrap:wrap;gap:5px}}
.hr{{font-size:12px;padding:4px 8px;border-radius:8px;background:var(--soft);border:1px solid var(--line)}}
.hr.best{{border-color:var(--gold);background:rgba(217,119,6,.16);font-weight:700}}
.warn-box{{background:rgba(220,38,38,.09);border:1px solid rgba(220,38,38,.3);border-radius:11px;padding:8px 10px;font-size:12.5px;color:var(--bad);font-weight:600}}
.filter-bar{{display:flex;gap:6px;flex-wrap:wrap;margin-bottom:8px}}
.filter-bar select,.filter-bar input{{border:1px solid var(--line);background:var(--soft);color:var(--ink);border-radius:9px;padding:5px 8px;font-size:12.5px}}
.hit-list{{display:flex;flex-direction:column;gap:5px;max-height:200px;overflow:auto}}
.hit{{padding:6px 9px;border-radius:10px;background:var(--soft);font-size:12px;cursor:pointer;display:flex;justify-content:space-between;align-items:center}}
.hit:hover{{background:var(--line)}}
.foot{{text-align:center;font-size:11px;color:var(--muted);margin-top:12px;padding:0 12px}}
</style>
</head>
<body>
<header class="top">
  <div class="top-bar">
    <div class="brand">🏮 Lịch Vạn Niên Việt Nam <span style="font-size:12px;opacity:.85">v{VERSION} · UTC+7</span></div>
    <div class="btn-row">
      <button class="btn" id="btnToday">Hôm nay</button>
      <a class="btn" href="LichAm_VN.ics" style="text-decoration:none">📥 File .ics iPhone</a>
    </div>
  </div>
</header>

<main class="wrap">
  <section class="card">
    <div class="cal-head">
      <div class="cal-title" id="calTitle">Tháng</div>
      <div class="cal-nav">
        <button class="nav-btn" id="prevM">◀</button>
        <button class="nav-btn" id="nextM">▶</button>
      </div>
    </div>
    <div class="wd-row"><div>T2</div><div>T3</div><div>T4</div><div>T5</div><div>T6</div><div>T7</div><div style="color:var(--red)">CN</div></div>
    <div class="grid" id="calGrid"></div>
    <div class="legend">
      <span>🟡 Đại Cát</span><span>🟢 Ngày Tốt</span><span>🟠 Ngày Kỵ</span><span>🔴 Đại Kỵ</span>
      <span style="margin-left:auto">Số nhỏ bên dưới là <b>Âm lịch</b></span>
    </div>
    <div class="sec" style="border-top:1px solid var(--line)">
      <div class="sec-t">🔎 Tìm nhanh ngày đẹp trong 60 ngày tới</div>
      <div class="filter-bar">
        <select id="fTask">
          <option value="Động thổ">🏗️ Động thổ / Khởi công</option>
          <option value="Xuất hành">✈️ Xuất hành / Công tác</option>
          <option value="Khai trương/Ký">✍️ Khai trương / Ký kết</option>
          <option value="Cưới hỏi">💍 Cưới hỏi / Ăn hỏi</option>
          <option value="Nhập trạch">🏠 Nhập trạch / Mua nhà</option>
          <option value="Cầu tài">💰 Cầu tài / Giao dịch</option>
        </select>
        <input id="fYear" type="number" min="1940" max="2026" placeholder="Năm sinh (vd 1990)" style="width:140px"/>
        <button class="nav-btn" id="btnFind">Lọc</button>
      </div>
      <div class="hit-list" id="hitList"></div>
    </div>
  </section>

  <section class="card" id="detailCard"></section>
</main>
<div class="foot">Thuật toán thiên văn Việt Nam (UTC+7, Hồ Ngọc Đức) · Quy ước Ngọc Hạp Thông Thư mang tính tham khảo văn hóa truyền thống.</div>

<script>
const DATA = {data_json};
const ALL_KEYS = Object.keys(DATA).sort();
const TODAY_ISO = (() => {{
  const now = new Date();
  const vn = new Date(now.getTime() + 420 * 60000);
  return vn.toISOString().slice(0,10);
}})();
let selISO = DATA[TODAY_ISO] ? TODAY_ISO : ALL_KEYS[0];
let viewY = +selISO.slice(0,4), viewM = +selISO.slice(5,7);
const CHI_LIST = ["Tý","Sửu","Dần","Mão","Thìn","Tỵ","Ngọ","Mùi","Thân","Dậu","Tuất","Hợi"];
const TASK_ICONS = {{"Động thổ":"🏗️","Xuất hành":"✈️","Khai trương/Ký":"✍️","Cưới hỏi":"💍","Nhập trạch":"🏠","Cầu tài":"💰"}};

function moonSVG(ld){{
  const cx=26, cy=26, r=22;
  const f = ((ld - 1) % 29.53) / 29.53; // 0 new, 0.5 full
  const phase = Math.cos(f * 2 * Math.PI); // 1 new, -1 full
  const k = Math.abs(phase) * r;
  let d;
  if (f <= 0.5) {{
    const sweep = phase >= 0 ? 0 : 1;
    d = `M ${{cx}} ${{cy-r}} A ${{r}} ${{r}} 0 0 1 ${{cx}} ${{cy+r}} A ${{k}} ${{r}} 0 0 ${{sweep}} ${{cx}} ${{cy-r}} Z`;
  }} else {{
    const sweep = phase >= 0 ? 1 : 0;
    d = `M ${{cx}} ${{cy-r}} A ${{r}} ${{r}} 0 0 0 ${{cx}} ${{cy+r}} A ${{k}} ${{r}} 0 0 ${{sweep}} ${{cx}} ${{cy-r}} Z`;
  }}
  return `<svg width="52" height="52" viewBox="0 0 52 52" aria-label="Pha trăng"><circle cx="26" cy="26" r="23" fill="#1F2937"/><path d="${{d}}" fill="#FDE68A"/><circle cx="26" cy="26" r="22" fill="none" stroke="#D97706" stroke-width="1.2"/></svg>`;
}}

function compassSVG(hyA, taA, haA){{
  const arrow = (deg, col, label) => deg < 0 ? "" : `
    <g transform="rotate(${{deg}} 60 60)">
      <line x1="60" y1="60" x2="60" y2="18" stroke="${{col}}" stroke-width="3.2" stroke-linecap="round"/>
      <polygon points="60,11 54,23 66,23" fill="${{col}}"/>
    </g>`;
  return `<svg width="112" height="112" viewBox="0 0 120 120" style="flex:0 0 112px">
    <circle cx="60" cy="60" r="52" fill="var(--soft)" stroke="var(--line)" stroke-width="2"/>
    <circle cx="60" cy="60" r="38" fill="none" stroke="var(--line)" stroke-dasharray="3 3"/>
    <text x="60" y="13" text-anchor="middle" font-size="10" font-weight="800" fill="var(--muted)">B</text>
    <text x="60" y="114" text-anchor="middle" font-size="10" font-weight="800" fill="var(--muted)">N</text>
    <text x="112" y="63" text-anchor="middle" font-size="10" font-weight="800" fill="var(--muted)">Đ</text>
    <text x="8" y="63" text-anchor="middle" font-size="10" font-weight="800" fill="var(--muted)">T</text>
    ${{arrow(haA, "#DC2626", "Hạc")}}
    ${{arrow(hyA, "#D97706", "Hỷ")}}
    ${{arrow(taA, "#059669", "Tài")}}
    <circle cx="60" cy="60" r="4.5" fill="var(--ink)"/>
  </svg>`;
}}

function renderCal(){{
  document.getElementById("calTitle").textContent = `Tháng ${{String(viewM).padStart(2,"0")}} / ${{viewY}}`;
  const grid = document.getElementById("calGrid");
  grid.innerHTML = "";
  const first = new Date(viewY, viewM-1, 1);
  const startOff = (first.getDay() + 6) % 7;
  const daysInM = new Date(viewY, viewM, 0).getDate();
  for(let i=0;i<startOff;i++){{ const b=document.createElement("div"); b.className="cell blank"; grid.appendChild(b); }}
  for(let day=1;day<=daysInM;day++){{
    const iso = `${{viewY}}-${{String(viewM).padStart(2,"0")}}-${{String(day).padStart(2,"0")}}`;
    const inf = DATA[iso];
    const c = document.createElement("div");
    const wd = new Date(viewY, viewM-1, day).getDay();
    c.className = "cell" + (wd===0?" sun":"") + (iso===TODAY_ISO?" today":"") + (iso===selISO?" sel":"");
    if(!inf){{ c.innerHTML = `<div class="sd">${{day}}</div>`; grid.appendChild(c); continue; }}
    const dotCls = inf.ti==="Đại Cát"?"d-dc":inf.ti==="Ngày Tốt"?"d-t":inf.ti==="Ngày Kỵ"?"d-k":inf.ti==="Đại Kỵ"?"d-dk":"";
    const ldTxt = inf.ld===1 || day===1 ? `${{inf.ld}}/${{inf.lm}}${{inf.lp?"N":""}}` : `${{inf.ld}}`;
    const meta = inf.hico ? `${{inf.hico}} ${{inf.gb.split(" ")[0]}}` : `${{inf.z}} ${{inf.sc}}đ`;
    c.innerHTML = `${{dotCls?`<span class="dot ${{dotCls}}"></span>`:""}}
      <div><div class="sd">${{day}}</div><div class="ld${{inf.ld===1||inf.ld===15?' m1':''}}">${{ldTxt}}</div></div>
      <div class="cell-meta">${{meta}}</div>`;
    c.onclick = () => {{ selISO = iso; renderCal(); renderDetail(); }};
    grid.appendChild(c);
  }}
}}

function renderDetail(){{
  const inf = DATA[selISO]; if(!inf) return;
  const d = selISO.slice(8,10), m = selISO.slice(5,7), y = selISO.slice(0,4);
  const tClass = s => (s==="Rất tốt"||s==="Tốt")?"st-ok":(s==="Tránh"?"st-bad":"st-mid");
  const pillCls = inf.ti==="Đại Cát"?"gold":inf.ti==="Ngày Tốt"?"ok":(inf.ti==="Ngày Kỵ"||inf.ti==="Đại Kỵ")?"bad":"";
  const warnHTML = inf.w.length ? `<div class="sec"><div class="warn-box">⚠️ ${{inf.w.join("<br/>• ")}}</div></div>` : "";
  const taskHTML = Object.entries(inf.tk).map(([k,v]) =>
    `<div class="task"><span>${{TASK_ICONS[k]||""}} <b>${{k}}</b></span><span class="${{tClass(v[0])}}">${{v[0]}}</span></div>`
  ).join("");
  const hrHTML = inf.gh.map(h => {{
    const isBest = inf.gdc.some(g => h.startsWith(g.split(" ")[0]));
    return `<span class="hr${{isBest?' best':''}}">${{isBest?'🌟 ':''}}${{h}}</span>`;
  }}).join("");

  document.getElementById("detailCard").innerHTML = `
    <div class="block-top">
      <div class="block-m">Tháng ${{m}} năm ${{y}}</div>
      <div class="block-d">${{+d}}</div>
      <div class="block-wd">${{inf.wd}} ${{inf.sti?`· ${{inf.sti}} ${{inf.st}}`:""}}</div>
      ${{inf.hol.length?`<div class="block-hol">${{inf.hico||"🎉"}} ${{inf.hol.join(" | ")}}</div>`:""}}
    </div>
    <div class="lunar-strip">
      ${{moonSVG(inf.ld)}}
      <div>
        <div class="lunar-big">${{inf.ld}}/${{inf.lm}}${{inf.lp?"N":""}} ÂL</div>
        <div style="font-size:12.5px;color:var(--muted);font-weight:600">Năm ${{inf.ccy}} · Tháng ${{inf.ccm}}</div>
        <div style="font-size:13px;font-weight:700;margin-top:2px">${{inf.z}} Ngày ${{inf.ccd}} · ${{inf.nai}} ${{inf.na}}</div>
      </div>
      <div style="text-align:center">
        <div style="font-size:22px;font-weight:900;color:var(--gold)">${{inf.sc}}</div>
        <div style="font-size:10px;color:var(--muted);font-weight:700">/ 100 điểm</div>
      </div>
    </div>
    <div class="sec">
      <span class="pill ${{pillCls}}">${{inf.te}} ${{inf.ti}}</span>
      <span class="pill ${{inf.hd?'ok':'bad'}}">${{inf.hd?'✨ Hoàng Đạo':'🌑 Hắc Đạo'}}: ${{inf.g}}</span>
      <span class="pill">📌 Trực ${{inf.tr}}</span>
      <span class="pill ${{inf.lug?'ok':''}}">Lục diệu: ${{inf.lu}}</span>
      ${{inf.s28?`<span class="pill">🔭 Sao ${{inf.s28}}</span>`:""}}
      <div style="font-size:12.5px;color:var(--muted);margin-top:6px">${{inf.trn}}</div>
    </div>
    <div class="sec"><div class="sec-t">📋 Đánh giá 6 việc lớn</div><div class="tasks">${{taskHTML}}</div></div>
    <div class="sec">
      <div class="sec-t">🧭 La bàn Hướng xuất hành</div>
      <div class="compass-wrap">
        ${{compassSVG(inf.hya, inf.taa, inf.haa)}}
        <div style="font-size:13px;line-height:1.7">
          <div><span style="color:#D97706;font-weight:800">● Hỷ Thần:</span> ${{inf.hy}}</div>
          <div><span style="color:#059669;font-weight:800">● Tài Thần:</span> ${{inf.ta}}</div>
          <div><span style="color:#DC2626;font-weight:800">● Hạc Thần:</span> ${{inf.ha || "Tại thiên (không phạm)"}}${{inf.hcf.length?` <b>[trùng ${{inf.hcf.join("/")}}]</b>`:""}}</div>
        </div>
      </div>
    </div>
    <div class="sec">
      <div class="sec-t">⏰ Giờ Hoàng Đạo (🌟 Đẹp nhất Lý Thuần Phong)</div>
      <div class="hours-grid">${{hrHTML}}</div>
      <div style="font-size:11.5px;color:var(--muted);margin-top:6px">Hắc Đạo: ${{inf.ghac.join(", ")}}</div>
    </div>
    <div class="sec">
      <div class="sec-t">👥 Tuổi hợp / xung</div>
      <div style="font-size:13px;line-height:1.6">
        • <b>Xung:</b> ${{inf.cx}} (chính xung: ${{inf.tkdx.join(", ")}}) · <b>Hại:</b> ${{inf.lha}}<br/>
        • <b>Hợp:</b> Lục hợp ${{inf.lh}} · Tam hợp ${{inf.th.join(", ")}}
      </div>
    </div>
    ${{warnHTML}}
  `;
}}

function findDays(){{
  const task = document.getElementById("fTask").value;
  const by = parseInt(document.getElementById("fYear").value, 10);
  const bChi = !isNaN(by) ? (by + 8) % 12 : null;
  const startIdx = Math.max(0, ALL_KEYS.indexOf(TODAY_ISO));
  const out = [];
  for(let i=startIdx; i<Math.min(ALL_KEYS.length, startIdx+60); i++){{
    const iso = ALL_KEYS[i], inf = DATA[iso], st = inf.tk[task]?.[0];
    if(st!=="Rất tốt" && st!=="Tốt") continue;
    let bonus=0, note="";
    const ci = CHI_LIST.indexOf(inf.ccd.split(" ")[1]);
    if(bChi!==null){{
      if(ci===(bChi+6)%12) continue;
      if(ci===(1-bChi+12)%12){{bonus=6;note="·Lục hợp";}}
      else if(ci===(bChi+4)%12||ci===(bChi+8)%12){{bonus=5;note="·Tam hợp";}}
    }}
    out.push({{iso, inf, rank:(st==="Rất tốt"?1:0)*200 + inf.sc + bonus, note}});
  }}
  out.sort((a,b)=>b.rank-a.rank || a.iso.localeCompare(b.iso));
  const box = document.getElementById("hitList");
  if(!out.length){{ box.innerHTML = `<div style="font-size:12px;color:var(--muted)">Không có ngày điểm cao phù hợp trong 60 ngày tới.</div>`; return; }}
  box.innerHTML = out.slice(0,8).map(h =>
    `<div class="hit" onclick="jump('${{h.iso}}')"><span>${{h.inf.te}} <b>${{h.iso.slice(8)}}/${{h.iso.slice(5,7)}}/${{h.iso.slice(0,4)}}</b> (${{h.inf.ld}}/${{h.inf.lm}} ÂL · ${{h.inf.ccd}}) ${{h.note}}</span><b>${{h.inf.sc}}đ</b></div>`
  ).join("");
}}
window.jump = iso => {{ selISO = iso; viewY = +iso.slice(0,4); viewM = +iso.slice(5,7); renderCal(); renderDetail(); }};
document.getElementById("prevM").onclick = () => {{ viewM--; if(viewM<1){{viewM=12;viewY--;}} if(!DATA[`${{viewY}}-${{String(viewM).padStart(2,"0")}}-01`]){{viewM++;if(viewM>12){{viewM=1;viewY++;}}}} renderCal(); }};
document.getElementById("nextM").onclick = () => {{ viewM++; if(viewM>12){{viewM=1;viewY++;}} if(!DATA[`${{viewY}}-${{String(viewM).padStart(2,"0")}}-01`]){{viewM--;if(viewM<1){{viewM=12;viewY--;}}}} renderCal(); }};
document.getElementById("btnToday").onclick = () => jump(DATA[TODAY_ISO]?TODAY_ISO:ALL_KEYS[0]);
document.getElementById("btnFind").onclick = findDays;
renderCal(); renderDetail(); findDays();
</script>
</body>
</html>"""

    # Ghi nguyên tử + tự kiểm toàn vẹn JSON nhúng trong HTML
    out_dir = os.path.dirname(os.path.abspath(out_html)) or "."
    fd, tmp_html = tempfile.mkstemp(prefix=".licham_html_", suffix=".html", dir=out_dir)
    os.close(fd)
    try:
        with open(tmp_html, "w", encoding="utf-8") as f:
            f.write(html_doc)
        # Tự kiểm lại payload HTML/JSON
        verify_txt = open(tmp_html, "r", encoding="utf-8").read()
        m = re.search(r"const DATA = (\{.*?\});\nconst ALL_KEYS", verify_txt, re.S)
        assert m, "Không tìm thấy payload JSON trong index.html"
        parsed = json.loads(m.group(1).replace("<\\/", "</"))
        assert len(parsed) == len(infos), f"Lệch số ngày HTML: {len(parsed)} vs {len(infos)}"
        assert (parsed["2026-02-17"]["ld"] == 1 if "2026-02-17" in parsed else True)
        assert (parsed["2030-02-02"]["ld"] == 1 if "2030-02-02" in parsed else True)
        os.replace(tmp_html, out_html)
        return len(html_doc.encode("utf-8"))
    finally:
        if os.path.exists(tmp_html):
            os.remove(tmp_html)


# ==============================================================================
# TÌM NGÀY ĐẸP CLI & DASHBOARD README.MD
# ==============================================================================
TASK_ALIASES = {
    "dong-tho": "Động thổ",
    "xuat-hanh": "Xuất hành",
    "khai-truong": "Khai trương/Ký",
    "cuoi-hoi": "Cưới hỏi",
    "nhap-trach": "Nhập trạch",
    "cau-tai": "Cầu tài",
}


def find_good_days(start_d, num_days, task_key, birth_year=None, limit=10):
    task_label = TASK_ALIASES[task_key]
    birth_chi = (birth_year + 8) % 12 if birth_year else None
    hits = []
    for i in range(num_days):
        info = evaluate_day(start_d + timedelta(days=i))
        st, _ = info["tasks"][task_label]
        if st not in ("Rất tốt", "Tốt"):
            continue
        age_note, bonus = "", 0
        if birth_chi is not None:
            if info["chi_idx"] == (birth_chi + 6) % 12:
                continue
            if info["chi_idx"] == (1 - birth_chi) % 12:
                age_note, bonus = " · Lục hợp tuổi", 6
            elif info["chi_idx"] in {(birth_chi + 4) % 12, (birth_chi + 8) % 12}:
                age_note, bonus = " · Tam hợp tuổi", 5
            elif info["chi_idx"] == (7 - birth_chi) % 12:
                age_note, bonus = " · Lục hại tuổi", -6
        hits.append((1 if st == "Rất tốt" else 0, info["score"] + bonus, age_note, info))
    hits.sort(key=lambda x: (-x[0], -x[1], x[3]["date"]))
    return [(h[3], h[2]) for h in hits[:limit]]


def write_readme_report(report_path, years, tier_counts, inv_report, rt_report, out_file, mode, html_path=None):
    today_vn = datetime.now(timezone(timedelta(hours=7))).date()
    total = rt_report["days_covered"]
    lines = [
        "# 🏮 Lịch Âm & Lịch Vạn Niên Việt Nam Pro",
        "",
        f"- **Phiên bản:** `v{VERSION}` (chế độ lưới iPhone: `{mode}` · `{rows_per_day_for_mode(mode)}` dòng/ngày)",
        f"- **Dải năm:** `{years[0]}–{years[-1]}` (`{total}` ngày, `{rt_report['events_parsed']}` sự kiện, `{rt_report['file_bytes'] / 1024:.1f} KB`)",
        f"- **Tự kiểm:** {inv_report['full_months_checked']} tháng đầy đủ · {inv_report['dong_chi_ok']} kỳ Đông Chí · {inv_report['giao_thua_ok']} Giao Thừa · max dòng `{rt_report['max_line_bytes']}/75 bytes` (an toàn emoji)",
        f"- **Cập nhật lúc:** `{datetime.now(timezone(timedelta(hours=7))).strftime('%Y-%m-%d %H:%M')} (UTC+7)`",
        "",
        "## Chú giải ký hiệu ngay trên bảng iPhone Calendar",
        "",
        "- **①** Số Âm lịch, pha Trăng/Lễ/Con giáp, cấp độ (`🌟` Đại Cát · `⭐` Ngày Tốt · `⚠️` Ngày Kỵ · `⛔` Đại Kỵ) & điểm",
        "- **②** Đánh giá nhanh 6 việc lớn: `🏗️` Động thổ · `✈️` Xuất hành · `✍️` Khai trương/Ký · `💍` Cưới hỏi · `🏠` Nhập trạch · `💰` Cầu tài (`✓` Tốt · `+` Khá · `·` Thường · `?` Cân nhắc · `×` Tránh)",
        "- **③** `🧭H:` Hướng Hỷ Thần · `T:` Tài Thần · `🚫` cảnh báo trùng Hạc Thần · `⏰` Giờ đẹp nhất Lý Thuần Phong",
        "",
        "## Phân bố hạng ngày",
        "",
        "| Hạng ngày | Số ngày | Tỷ lệ |",
        "| :--- | ---: | ---: |",
    ]
    for tier in ["Đại Cát", "Ngày Tốt", "Bình thường", "Ngày Kỵ", "Đại Kỵ"]:
        c = tier_counts.get(tier, 0)
        lines.append(f"| {tier} | {c} | {c * 100 / total:.1f}% |")

    lines.extend(["", "## Gợi ý ngày đẹp trong 60 ngày tới", ""])
    for key, title in [
        ("dong-tho", "🏗️ Động thổ / Khởi công"),
        ("xuat-hanh", "✈️ Xuất hành / Công tác"),
        ("khai-truong", "✍️ Khai trương / Ký kết"),
        ("cuoi-hoi", "💍 Cưới hỏi / Ăn hỏi"),
    ]:
        picks = find_good_days(today_vn, 60, key, limit=5)
        lines.append(f"### {title}")
        if not picks:
            lines.append("- Chưa có ngày điểm cao trong 60 ngày tới.")
        else:
            for p, _ in picks:
                lines.append(
                    f"- **{p['date'].strftime('%d/%m/%Y')}** ({p['ld']}/{p['lm']} ÂL, {p['zodiac']} {p['can_chi_day']}) — "
                    f"`{p['score']}/100` · {p['god_name']} · Trực {p['truc_name']} · "
                    f"Hỷ {p['hy_than']}, Tài {p['tai_than']} · ⏰ {p['best_hour_compact']}"
                )
        lines.append("")

    lines.extend(["## Mốc Tết & Tháng nhuận", "", "| Năm | Mùng 1 Tết (DL) |", "| :--- | :--- |"])
    for td, cc in inv_report["tet_dates"]:
        lines.append(f"| {cc} ({td[:4]}) | {td[8:]}/{td[5:7]}/{td[:4]} |")
    if inv_report["leap_months"]:
        lines.append("")
        lines.append("**Tháng nhuận:** " + ", ".join(f"{m} (từ {d[8:]}/{d[5:7]}/{d[:4]})" for d, m in inv_report["leap_months"]))
    lines.extend(["", f"Đăng ký nút **Raw** của `{out_file}` trong iPhone Calendar."])
    if html_path:
        lines.append(f"Bản **Lịch Vạn Niên Visual** (có số ÂL nhỏ dưới số DL + đồ họa SVG): `{html_path}` (bật GitHub Pages để mở trực tiếp trên Safari).")

    with open(report_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")


def main():
    global CUSTOM_LUNAR_EVENTS, CUSTOM_SOLAR_EVENTS, STAR_28_OFFSET
    parser = argparse.ArgumentParser(description="Lịch Âm & Vạn Niên Việt Nam Pro v4.0")
    parser.add_argument("--start", type=int, default=DEFAULT_START_YEAR)
    parser.add_argument("--end", type=int, default=DEFAULT_END_YEAR)
    parser.add_argument("--out", type=str, default=DEFAULT_OUTPUT_FILE)
    parser.add_argument("--rolling", action="store_true")
    parser.add_argument("--rolling-years", type=int, default=DEFAULT_ROLLING_YEARS)
    parser.add_argument("--mode", choices=["compact", "balanced", "full"], default=GRID_DISPLAY_MODE)
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--report-md", type=str, default=None)
    parser.add_argument("--html", type=str, default=None, help="Xuất thêm trang web trực quan index.html")
    parser.add_argument("--find-good", choices=list(TASK_ALIASES.keys()))
    parser.add_argument("--from", dest="from_date", type=str, default=None)
    parser.add_argument("--days", type=int, default=60)
    parser.add_argument("--birth-year", type=int, default=None)
    args = parser.parse_args()

    CUSTOM_LUNAR_EVENTS, CUSTOM_SOLAR_EVENTS, mode, cfg_notes = sanitize_config(
        CUSTOM_LUNAR_EVENTS, CUSTOM_SOLAR_EVENTS, args.mode
    )
    for note in cfg_notes:
        print(f"WARN | Tự sửa cấu hình: {note}")

    STAR_28_OFFSET, s28_warn = resolve_star_28_offset(STAR_28_ANCHOR_DATE, STAR_28_ANCHOR_NAME)
    if s28_warn:
        print(f"WARN | {s28_warn}")

    if args.find_good:
        sd = datetime.strptime(args.from_date, "%Y-%m-%d").date() if args.from_date else datetime.now(timezone(timedelta(hours=7))).date()
        picks = find_good_days(sd, args.days, args.find_good, args.birth_year, limit=10)
        suffix = f", tuổi {get_can_chi_year(args.birth_year)}" if args.birth_year else ""
        print(f"=== NGÀY ĐẸP: {TASK_ALIASES[args.find_good]} ({sd} + {args.days} ngày{suffix}) ===")
        for p, age_note in picks:
            print(f"  {p['date']} ({p['weekday']}) | {p['ld']:2d}/{p['lm']:2d} ÂL | {p['zodiac']} {p['can_chi_day']:9s} | "
                  f"{p['score']:2d}/100 | {p['god_name']:10s} | Trực {p['truc_name']:5s} | "
                  f"Hỷ:{p['hy_than']} Tài:{p['tai_than']} | ⏰{p['best_hour_compact']}{age_note}")
        return

    if args.rolling:
        cur_year = datetime.now(timezone(timedelta(hours=7))).year
        span = max(1, min(15, args.rolling_years))
        years = list(range(cur_year, cur_year + span))
    else:
        if args.start > args.end:
            print("WARN | Tự sửa cấu hình: --start > --end, tự đảo thứ tự")
            args.start, args.end = args.end, args.start
        years = list(range(args.start, args.end + 1))

    if args.selftest:
        # 1. Self-heal byte repair + grapheme-safe emoji fold test
        broken = (
            "\ufeffBEGIN:VCALENDAR\nVERSION:2.0\n"
            "SUMMARY:① 29/11 🏗️✓ ✈️✓ ✍️✓ Kiểm\x07 thử dòng siêu dài tiếng Việt kèm biểu tượng ⚠️⚠️⚠️ và 🇻🇳🇻🇳🇻🇳 để kiểm chứng gập dòng an toàn emoji\n"
            "END:VCALENDAR\n"
        ).encode("utf-8")
        fixed = auto_repair_ics_bytes(broken).decode("utf-8")
        assert "\ufeff" not in fixed and "\x07" not in fixed
        assert "\n" not in fixed.replace("\r\n", "")
        flines = fixed.split("\r\n")[:-1]
        assert max(len(l.encode("utf-8")) for l in flines) <= 75
        for l in flines:
            if l.startswith(" ") and len(l) > 1:
                assert l[1] not in ("\ufe0f", "\ufe0e", "\u200d", "\u20e3")

        # 2. Config + 28-star conflict auto-disable test
        fl, fs, fm, notes = sanitize_config({(99, 1): "Sai", (12, 8): " Giỗ\x07 Ông "}, "bad", "invalid-mode")
        assert fl == {(12, 8): "Giỗ Ông"} and fs == {} and fm == "full" and len(notes) == 3
        off_bad, warn_bad = resolve_star_28_offset("2026-12-22", "Giác")
        assert off_bad is None and warn_bad is not None

        # 3. Full build + invariants + multi-row round-trip + HTML integrity
        fd, tmp_ics = tempfile.mkstemp(suffix=".ics")
        os.close(fd)
        fd2, tmp_html = tempfile.mkstemp(suffix=".html")
        os.close(fd2)
        try:
            infos, counts, inv, rt, repaired = atomic_build_and_verify(years, tmp_ics, mode=mode)
            h_bytes = build_web_html(infos, years, tmp_html)
            print("OK | Self-Heal tests passed (BOM + CRLF + ctrl chars + grapheme-safe emoji fold + config + star28)")
            print(f"OK | Invariants: {inv}")
            print(f"OK | ICS round-trip ({mode}): {rt} | auto_repaired={repaired}")
            print(f"OK | HTML verified: {h_bytes / 1024:.1f} KB")
            print(f"OK | Tiers: {dict(counts)}")
        finally:
            for p in (tmp_ics, tmp_html):
                if os.path.exists(p):
                    os.remove(p)
        return

    infos, tier_counts, inv_report, rt_report, repaired = atomic_build_and_verify(years, args.out, mode=mode)
    print(f"OK | File: {args.out} ({rt_report['file_bytes'] / 1024:.1f} KB, mode={mode}, auto_repaired={repaired})")
    print(f"OK | Events: {rt_report['events_parsed']} ({rt_report['days_covered']} ngày x {rows_per_day_for_mode(mode)} dòng) | Max line: {rt_report['max_line_bytes']}/75 bytes")
    print(f"OK | Tiers: {dict(tier_counts)}")

    if args.html:
        hb = build_web_html(infos, years, args.html)
        print(f"OK | Web Visual HTML: {args.html} ({hb / 1024:.1f} KB)")

    if args.report_md:
        write_readme_report(args.report_md, years, tier_counts, inv_report, rt_report, args.out, mode, args.html)
        print(f"OK | Report Markdown: {args.report_md}")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Lịch Âm & Lịch Vạn Niên Việt Nam Pro (v3.0) cho iPhone Calendar
- Thuật toán thiên văn Việt Nam (UTC+7, Hồ Ngọc Đức), đầy đủ tháng nhuận & 24 Tiết khí.
- Trọn bộ tính năng Lịch Vạn Niên kiểu ứng dụng iOS (không quảng cáo, dùng thẳng trong Apple Calendar):
  * Can Chi (Năm / Tháng / Ngày), Ngũ hành Nạp Âm (60 Hoa Giáp), Thứ trong tuần
  * 12 Thần Sát (đầy đủ 6 sao Hoàng Đạo & 6 sao Hắc Đạo)
  * 12 Trực (theo tháng Tiết khí) & Khổng Minh Lục Diệu (6 trạng thái xuất hành)
  * Hướng xuất hành: Hỷ Thần, Tài Thần, Hạc Thần (cảnh báo khi hướng xấu trùng hướng tốt)
  * Giờ Hoàng Đạo, Giờ Hắc Đạo & Giờ Đẹp Nhất (giao thoa Hoàng Đạo + Lý Thuần Phong)
  * Tuổi hợp / xung: Thiên khắc địa xung, Lục xung, Lục hợp, Tam hợp, Lục hại
  * 6 nhóm Hung nhật (Ngọc Hạp Thông Thư): Dương Công Kỵ, Thọ Tử, Sát Chủ, Tam Nương, Nguyệt Kỵ, Vãng Vong
  * Chấm điểm ngày (5–98) & đánh giá 6 việc lớn: Động thổ/Khởi công, Xuất hành,
    Khai trương/Ký kết, Cưới hỏi, Nhập trạch/Mua nhà, Cầu tài/Giao dịch.
- Tùy chọn plugin Nhị Thập Bát Tú (28 sao): điền 1 mốc ngày đã đối chiếu để tự bật.
- Kiến trúc Tự kiểm – Tự sửa – Tự hoàn thiện:
  * sanitize_config(): tự chuẩn hóa cấu hình, loại bỏ mục lỗi thay vì làm sập workflow.
  * Atomic write (.tmp -> kiểm chứng thiên văn + semantic audit + round-trip RFC 5545
    -> auto_repair_ics_bytes() nếu lỗi -> os.replace() bảo vệ file đang chạy live).
  * CLI mở rộng: --rolling, --selftest, --report-md README.md, --find-good (lọc theo tuổi).
"""

import argparse
import math
import os
import re
import tempfile
from collections import Counter
from datetime import date, datetime, timedelta, timezone

# ==============================================================================
# CẤU HÌNH NGƯỜI DÙNG
# ==============================================================================
VERSION = "3.0"
DEFAULT_START_YEAR = 2026
DEFAULT_END_YEAR = 2035
DEFAULT_OUTPUT_FILE = "LichAm_VN.ics"
CALENDAR_NAME = "Lịch Âm & Ngày Tốt VN"
CALENDAR_COLOR = "#D97706"  # Cam ấm (RFC 7986)

# Ngày giỗ / kỷ niệm riêng theo Âm lịch: (ngày, tháng): "Tên sự kiện"
# Ví dụ: {(12, 8): "Giỗ Ông Nội", (29, 9): "Kỷ niệm gia đình"}
CUSTOM_LUNAR_EVENTS = {}

# Ngày kỷ niệm riêng theo Dương lịch: (ngày, tháng): "Tên sự kiện"
CUSTOM_SOLAR_EVENTS = {}

# Nhắc hẹn tự động (VALARM) CHỈ áp dụng cho sự kiện trong CUSTOM_*_EVENTS
ENABLE_CUSTOM_REMINDER = True
REMINDER_DAYS_BEFORE = 1   # Nhắc trước 1 ngày
REMINDER_HOUR = 7          # Lúc 07:00 sáng

# Tùy chọn hiển thị
SHOW_HAC_DAO_HOURS = True

# Plugin Nhị Thập Bát Tú (28 sao) — mặc định tắt để tránh sai lệch khi chưa đối chiếu mốc.
# Để bật: điền 1 ngày dương lịch (YYYY-MM-DD) và đúng tên sao lấy từ app Lịch Vạn Niên của bạn.
# Ví dụ: STAR_28_ANCHOR_DATE = "2026-12-22", STAR_28_ANCHOR_NAME = "Thất"
STAR_28_ANCHOR_DATE = None
STAR_28_ANCHOR_NAME = None

# ==============================================================================
# BẢNG TRA CỨU THIÊN VĂN & LỊCH VẠN NIÊN VIỆT NAM (Ngọc Hạp Thông Thư)
# ==============================================================================
CAN = ["Giáp", "Ất", "Bính", "Đinh", "Mậu", "Kỷ", "Canh", "Tân", "Nhâm", "Quý"]
CHI = ["Tý", "Sửu", "Dần", "Mão", "Thìn", "Tỵ", "Ngọ", "Mùi", "Thân", "Dậu", "Tuất", "Hợi"]
WEEKDAYS_VN = ["Thứ Hai", "Thứ Ba", "Thứ Tư", "Thứ Năm", "Thứ Sáu", "Thứ Bảy", "Chủ Nhật"]

# 30 Ngũ hành Nạp Âm (chỉ số = idx60 // 2)
NAP_AM_30 = [
    "Hải Trung Kim", "Lư Trung Hỏa", "Đại Lâm Mộc", "Lộ Bàng Thổ", "Kiếm Phong Kim",
    "Sơn Đầu Hỏa", "Giản Hạ Thủy", "Thành Đầu Thổ", "Bạch Lạp Kim", "Dương Liễu Mộc",
    "Tuyền Trung Thủy", "Ốc Thượng Thổ", "Tích Lịch Hỏa", "Tùng Bách Mộc", "Trường Lưu Thủy",
    "Sa Trung Kim", "Sơn Hạ Hỏa", "Bình Địa Mộc", "Bích Thượng Thổ", "Kim Bạch Kim",
    "Phúc Đăng Hỏa", "Thiên Hà Thủy", "Đại Trạch Thổ", "Thoa Xuyến Kim", "Tang Đố Mộc",
    "Đại Khê Thủy", "Sa Trung Thổ", "Thiên Thượng Hỏa", "Thạch Lựu Mộc", "Đại Hải Thủy",
]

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

# 24 Tiết khí theo cung kinh độ Mặt Trời (mỗi 15° từ 0° = Xuân Phân)
SOLAR_TERMS = [
    "Xuân Phân", "Thanh Minh", "Cốc Vũ", "Lập Hạ", "Tiểu Mãn", "Mang Chủng",
    "Hạ Chí", "Tiểu Thử", "Đại Thử", "Lập Thu", "Xử Thử", "Bạch Lộ",
    "Thu Phân", "Hàn Lộ", "Sương Giáng", "Lập Đông", "Tiểu Tuyết", "Đại Tuyết",
    "Đông Chí", "Tiểu Hàn", "Đại Hàn", "Lập Xuân", "Vũ Thủy", "Kinh Trập"
]

# 12 Trực (Kiến Trừ Thập Nhị Khách): (tên, mô tả ngắn, điểm)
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

# Khổng Minh Lục Diệu (áp dụng cho cả ngày & giờ xuất hành Lý Thuần Phong)
LUC_DIEU = [
    ("Đại An", True, 10),
    ("Lưu Niên", False, -4),
    ("Tốc Hỷ", True, 8),
    ("Xích Khẩu", False, -6),
    ("Tiểu Cát", True, 10),
    ("Không Vong", False, -10),
]

# 28 Sao Nhị Thập Bát Tú (dùng khi người dùng bật STAR_28_ANCHOR_*)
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
WEEKDAY_ELEMENT = ["Nguyệt", "Hỏa", "Thủy", "Mộc", "Kim", "Thổ", "Nhật"]  # T2..CN (jd % 7)

# Hướng xuất hành theo Thiên Can ngày (Ngọc Hạp Thông Thư / Lịch Vạn Niên VN)
HY_THAN_BY_CAN = [
    "Đông Bắc", "Tây Bắc", "Tây Nam", "Chính Nam", "Đông Nam",
    "Đông Bắc", "Tây Bắc", "Tây Nam", "Chính Nam", "Đông Nam",
]
TAI_THAN_BY_CAN = [
    "Đông Nam", "Đông Nam", "Chính Đông", "Chính Đông", "Chính Bắc",
    "Chính Nam", "Tây Nam", "Tây Nam", "Chính Tây", "Chính Tây",
]


def get_hac_than(idx60):
    """Hướng Hạc Thần theo 60 Hoa Giáp (44 ngày hạ giới, 16 ngày tại thiên)."""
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
    (1, 1): "Mùng 1 Tết Nguyên Đán",
    (2, 1): "Mùng 2 Tết Nguyên Đán",
    (3, 1): "Mùng 3 Tết Nguyên Đán",
    (15, 1): "Tết Nguyên Tiêu",
    (3, 3): "Tết Hàn Thực",
    (10, 3): "Giỗ Tổ Hùng Vương",
    (15, 4): "Lễ Phật Đản",
    (5, 5): "Tết Đoan Ngọ",
    (15, 7): "Lễ Vu Lan",
    (15, 8): "Tết Trung Thu",
    (23, 12): "Ông Công Ông Táo",
}

SOLAR_HOLIDAYS = {
    (1, 1): "Tết Dương Lịch",
    (30, 4): "Giải phóng miền Nam",
    (1, 5): "Quốc tế Lao động",
    (2, 9): "Quốc khánh Việt Nam",
}

TAM_NUONG_DAYS = {3, 7, 13, 18, 22, 27}
NGUYET_KY_DAYS = {5, 14, 23}

SAT_CHU_BY_MONTH = {
    1: 5, 2: 0, 3: 7, 4: 3, 5: 8, 6: 10,
    7: 1, 8: 11, 9: 6, 10: 9, 11: 2, 12: 4,
}
THO_TU_BY_MONTH = {
    1: 10, 2: 4, 3: 11, 4: 5, 5: 0, 6: 6,
    7: 1, 8: 7, 9: 2, 10: 8, 11: 3, 12: 9,
}
VANG_VONG_BY_MONTH = {
    1: 2, 2: 5, 3: 8, 4: 11,
    5: 3, 6: 6, 7: 9, 8: 0,
    9: 4, 10: 7, 11: 10, 12: 1,
}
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
    """Kiểm chứng mốc 28 sao (phải khớp đúng ngũ hành ngày trong tuần)."""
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
# ĐỘNG CƠ LỊCH VẠN NIÊN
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
    for gi in hd_indices:
        ltp_idx = (lm + ld + (gi % 6) - 2) % 6
        ltp_name, ltp_good, _ = LUC_DIEU[ltp_idx]
        if ltp_good:
            gio_dai_cat.append(f"{CHI[gi]} [{ltp_name}]")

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
        badge, tier = " ⛔", "Đại Kỵ"
        rating = f"Đại Kỵ ({score}/100)"
    elif k_warnings:
        badge, tier = " ⚠️", "Ngày Kỵ"
        rating = f"Ngày Kỵ ({score}/100)"
    elif is_hoang_dao and truc_idx in GOOD_TRUC_IDX and not soft_warnings and score >= 78:
        badge, tier = " 🌟", "Đại Cát"
        rating = f"Đại Cát ({score}/100) — Hoàng Đạo + Trực {truc_name} + {luc_dieu_name}"
    elif is_hoang_dao or (score >= 62 and truc_idx in GOOD_TRUC_IDX and not soft_warnings):
        badge, tier = " ⭐", "Ngày Tốt"
        tag = f"Hoàng Đạo" if is_hoang_dao else f"Trực {truc_name} + {luc_dieu_name}"
        rating = f"Ngày Tốt ({score}/100) — {tag}"
    else:
        badge, tier = "", "Bình thường"
        rating = f"Bình thường / Hắc Đạo ({score}/100)"

    tasks = {
        "Động thổ": _rate_task(is_hoang_dao, truc_idx, {4, 5, 8, 10}, {0, 6, 7, 11}, all_blockers, vv_blocker, luc_dieu_good),
        "Xuất hành": _rate_task(is_hoang_dao, truc_idx, {0, 4, 8, 10}, {6, 7, 11}, all_blockers, vv_blocker, luc_dieu_good),
        "Khai trương/Ký": _rate_task(is_hoang_dao, truc_idx, {0, 2, 4, 5, 8, 10}, {6, 7, 11}, all_blockers, [], luc_dieu_good),
        "Cưới hỏi": _rate_task(is_hoang_dao, truc_idx, {1, 2, 4, 8, 10}, {6, 7, 11}, all_blockers, [], luc_dieu_good),
        "Nhập trạch": _rate_task(is_hoang_dao, truc_idx, {2, 4, 8, 10}, {6, 7, 11}, all_blockers, vv_blocker, luc_dieu_good),
        "Cầu tài": _rate_task(is_hoang_dao, truc_idx, {2, 4, 8, 9, 10}, {6, 7}, all_blockers, [], luc_dieu_good),
    }

    holidays, custom_hits = [], []
    if leap == 0 and (ld, lm) in LUNAR_HOLIDAYS:
        holidays.append(LUNAR_HOLIDAYS[(ld, lm)])
    if leap == 0 and (ld, lm) in CUSTOM_LUNAR_EVENTS:
        custom_hits.append(CUSTOM_LUNAR_EVENTS[(ld, lm)])
        holidays.append(CUSTOM_LUNAR_EVENTS[(ld, lm)])

    tomorrow = d + timedelta(days=1)
    tld, tlm, _, tleap, _ = solar_to_lunar(tomorrow.day, tomorrow.month, tomorrow.year)
    if tld == 1 and tlm == 1 and tleap == 0:
        holidays.append("Tất Niên / Giao Thừa")

    if (d.day, d.month) in SOLAR_HOLIDAYS:
        holidays.append(SOLAR_HOLIDAYS[(d.day, d.month)])
    if (d.day, d.month) in CUSTOM_SOLAR_EVENTS:
        custom_hits.append(CUSTOM_SOLAR_EVENTS[(d.day, d.month)])
        holidays.append(CUSTOM_SOLAR_EVENTS[(d.day, d.month)])

    return {
        "date": d, "tomorrow": tomorrow, "weekday": WEEKDAYS_VN[d.weekday()],
        "ld": ld, "lm": lm, "ly": ly, "leap": leap, "jd": jd,
        "can_idx": can_idx, "chi_idx": chi_idx, "idx60": idx60,
        "can_chi_day": can_chi_day, "can_chi_month": can_chi_month, "can_chi_year": can_chi_year,
        "nap_am": nap_am, "god_name": god_name, "is_hoang_dao": is_hoang_dao,
        "solar_term": solar_term, "truc_idx": truc_idx, "truc_name": truc_name, "truc_note": truc_note,
        "luc_dieu_name": luc_dieu_name, "luc_dieu_good": luc_dieu_good, "star28": star28,
        "hy_than": hy_than, "tai_than": tai_than, "hac_than": hac_than, "hac_conflicts": hac_conflicts,
        "gio_hoang_dao_full": gio_hoang_dao_full, "gio_hac_dao": gio_hac_dao, "gio_dai_cat": gio_dai_cat,
        "chi_xung_idx": chi_xung, "chi_xung": CHI[chi_xung],
        "tkdx": tkdx, "luc_hop": luc_hop, "tam_hop": tam_hop, "luc_hai": luc_hai,
        "major_warnings": major_warnings, "k_warnings": k_warnings, "soft_warnings": soft_warnings,
        "score": score, "badge": badge, "tier": tier, "rating": rating,
        "tasks": tasks, "holidays": holidays, "custom_hits": custom_hits,
    }


def _fmt_task_pair(t1, r1, t2, r2):
    def one(name, res):
        st, why = res
        return f"{name}: {st} ({why})" if why else f"{name}: {st}"
    return f"• {one(t1, r1)} | {one(t2, r2)}"


def format_event_text(info):
    leap_txt = "N" if info["leap"] else ""
    date_label = f"{info['ld']}/{info['lm']}{leap_txt} ÂL"

    if info["custom_hits"]:
        prefix = "🕯️ "
    elif info["holidays"]:
        prefix = "🎉 "
    elif info["ld"] == 1:
        prefix = "🌑 "
    elif info["ld"] == 15:
        prefix = "🌕 "
    else:
        prefix = ""

    extra_tag = ""
    if info["custom_hits"]:
        extra_tag = f" - {info['custom_hits'][0]}"
    elif info["holidays"]:
        extra_tag = f" - {info['holidays'][0]}"
    elif info["solar_term"]:
        extra_tag = f" ({info['solar_term']})"

    summary = f"{prefix}{date_label}{info['badge']}{extra_tag}"

    desc = [
        f"{info['weekday']}, {info['date'].strftime('%d/%m/%Y')} DL | {info['ld']}/{info['lm']}{'N' if info['leap'] else ''}/{info['ly']} ÂL",
        f"Can Chi: {info['can_chi_day']} · Tháng {info['can_chi_month']} · Năm {info['can_chi_year']}",
        f"Nạp âm: {info['nap_am']} | Lục diệu: {info['luc_dieu_name']} ({'Tốt' if info['luc_dieu_good'] else 'Xấu'})",
        f"Thần sát: {info['god_name']} ({'Hoàng Đạo' if info['is_hoang_dao'] else 'Hắc Đạo'})",
        f"Trực {info['truc_name']}: {info['truc_note']}",
        f"Đánh giá: {info['rating']}",
    ]
    if info["star28"]:
        s_name, s_elem, s_good = info["star28"]
        desc.append(f"Sao 28 tú: {s_name} ({s_elem} — {'Cát' if s_good else 'Hung'})")
    if info["solar_term"]:
        desc.append(f"Tiết khí: {info['solar_term']}")
    if info["holidays"]:
        desc.append(f"Lễ/Sự kiện: {' | '.join(info['holidays'])}")

    hac_str = f"Tránh (Hạc Thần): {info['hac_than']}" if info["hac_than"] else "Hạc Thần: Tại thiên (không phạm)"
    if info["hac_conflicts"]:
        hac_str += f" [trùng {'/'.join(info['hac_conflicts'])}]"
    desc.extend([
        "[HƯỚNG XUẤT HÀNH]",
        f"• Hỷ Thần: {info['hy_than']} | Tài Thần: {info['tai_than']}",
        f"• {hac_str}",
        "[GIỜ TỐT]",
    ])
    if info["gio_dai_cat"]:
        desc.append(f"• Đẹp nhất (HĐ + Lý Thuần Phong): {', '.join(info['gio_dai_cat'])}")
    desc.append(f"• Hoàng Đạo: {', '.join(info['gio_hoang_dao_full'])}")
    if SHOW_HAC_DAO_HOURS:
        desc.append(f"• Hắc Đạo: {', '.join(info['gio_hac_dao'])}")

    t = info["tasks"]
    desc.extend([
        "[CÔNG VIỆC]",
        _fmt_task_pair("Động thổ", t["Động thổ"], "Xuất hành", t["Xuất hành"]),
        _fmt_task_pair("Khai trương/Ký", t["Khai trương/Ký"], "Cưới hỏi", t["Cưới hỏi"]),
        _fmt_task_pair("Nhập trạch", t["Nhập trạch"], "Cầu tài", t["Cầu tài"]),
        "[TUỔI HỢP / XUNG]",
        f"• Xung: {info['chi_xung']} ({', '.join(info['tkdx'])}) | Hại: {info['luc_hai']}",
        f"• Hợp: Lục hợp {info['luc_hop']} · Tam hợp {', '.join(info['tam_hop'])}",
    ])

    warns = info["major_warnings"] + info["k_warnings"] + info["soft_warnings"]
    if warns:
        desc.append("[LƯU Ý / KIÊNG KỴ]")
        desc.extend(f"• {w}" for w in warns)

    return summary, "\n".join(desc)


# ==============================================================================
# TỰ KIỂM – TỰ SỬA – GHI NGUYÊN TỬ RFC 5545 / RFC 7986
# ==============================================================================
CTRL_CHAR_RE = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]")


def sanitize_config(custom_lunar, custom_solar):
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
    return fixed_lunar, fixed_solar, notes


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
    for ch in line:
        if len((cur + ch).encode("utf-8")) > max_octets:
            chunks.append(cur)
            cur = " " + ch
        else:
            cur += ch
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


def build_ics_to_path(years, out_path):
    dtstamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    cal_title = f"{CALENDAR_NAME} ({years[0]}–{years[-1]})"
    cal_desc = (
        f"Lịch Âm & Lịch Vạn Niên VN (UTC+7) v{VERSION}: Can Chi, Nạp Âm, 12 Thần Sát, "
        "12 Trực, Tiết khí, Lục diệu, Hướng xuất hành, Giờ đẹp Lý Thuần Phong, Tuổi xung & 6 việc lớn. "
        "🌟 Đại Cát · ⭐ Ngày Tốt · ⚠️ Ngày Kỵ · ⛔ Đại Kỵ · 🎉 Lễ Tết · 🕯️ Sự kiện riêng."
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
    for y in years:
        d = date(y, 1, 1)
        end = date(y, 12, 31)
        while d <= end:
            info = evaluate_day(d)
            infos.append(info)
            tier_counts[info["tier"]] += 1
            summary, desc = format_event_text(info)
            dt_start = d.strftime("%Y%m%d")
            dt_end = info["tomorrow"].strftime("%Y%m%d")
            cat = info["tier"] if not info["holidays"] else f"{info['tier']},Lễ Tết"

            raw_lines.extend([
                "BEGIN:VEVENT",
                f"UID:licham-vn-{dt_start}@local",
                f"DTSTAMP:{dtstamp}",
                f"DTSTART;VALUE=DATE:{dt_start}",
                f"DTEND;VALUE=DATE:{dt_end}",
                f"SUMMARY:{ics_escape(summary)}",
                f"DESCRIPTION:{ics_escape(desc)}",
                f"CATEGORIES:{ics_escape(cat)}",
                "STATUS:CONFIRMED",
                "TRANSP:TRANSPARENT",
            ])
            if info["custom_hits"] and ENABLE_CUSTOM_REMINDER:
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
    return infos, tier_counts, len(content)


def verify_ics_roundtrip(ics_path, years, expected_events):
    raw = open(ics_path, "rb").read()
    text = raw.decode("utf-8")
    assert "\r\n" in text and "\n" not in text.replace("\r\n", ""), "Không phải CRLF thuần"
    assert not CTRL_CHAR_RE.search(text.replace("\r\n", "")), "Có ký tự điều khiển lạ"
    assert text.startswith("BEGIN:VCALENDAR\r\n") and text.endswith("END:VCALENDAR\r\n")
    max_octets = max(len(l.encode("utf-8")) for l in text.split("\r\n")[:-1])
    assert max_octets <= 75, f"Dòng vượt 75 bytes: {max_octets}"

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

    assert len(events) == expected_events
    assert len({e["UID"] for e in events}) == expected_events
    assert any(l == "REFRESH-INTERVAL;VALUE=DURATION:P1W" for l in unfolded)
    assert any(l == "X-PUBLISHED-TTL:P1W" for l in unfolded)

    expected_d = date(years[0], 1, 1)
    for ev in events:
        assert ev.get("TRANSP") == "TRANSPARENT" and ev.get("STATUS") == "CONFIRMED"
        assert ev.get("SUMMARY") and ev.get("DESCRIPTION")
        dt_s = datetime.strptime(ev["DTSTART"], "%Y%m%d").date()
        dt_e = datetime.strptime(ev["DTEND"], "%Y%m%d").date()
        assert dt_s == expected_d and dt_e == dt_s + timedelta(days=1)
        expected_d = dt_e
    assert expected_d == date(years[-1], 12, 31) + timedelta(days=1)
    return {"events_parsed": len(events), "max_line_bytes": max_octets, "file_bytes": len(raw)}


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

        # Semantic audit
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

    # Mốc đối chiếu Tết VN (UTC+7) & tháng nhuận
    assert solar_to_lunar(17, 2, 2026)[:4] == (1, 1, 2026, 0)
    assert solar_to_lunar(6, 2, 2027)[:4] == (1, 1, 2027, 0)
    assert solar_to_lunar(2, 2, 2030)[:4] == (1, 1, 2030, 0)  # VN khác TQ (3/2)
    assert solar_to_lunar(23, 6, 2028)[:4] == (1, 5, 2028, 1)
    assert solar_to_lunar(22, 12, 2033)[:4] == (1, 11, 2033, 1)

    return {
        "full_months_checked": len(month_lengths),
        "dong_chi_ok": dong_chi_ok,
        "giao_thua_ok": giao_thua_ok,
        "tet_dates": tet_list,
        "leap_months": leap_months,
    }


def atomic_build_and_verify(years, out_path):
    out_dir = os.path.dirname(os.path.abspath(out_path)) or "."
    fd, tmp_path = tempfile.mkstemp(prefix=".licham_tmp_", suffix=".ics", dir=out_dir)
    os.close(fd)
    repaired = False
    try:
        infos, tier_counts, _ = build_ics_to_path(years, tmp_path)
        inv_report = run_invariants_and_semantic_tests(infos)
        try:
            rt_report = verify_ics_roundtrip(tmp_path, years, len(infos))
        except AssertionError:
            fixed = auto_repair_ics_bytes(open(tmp_path, "rb").read())
            with open(tmp_path, "wb") as f:
                f.write(fixed)
            rt_report = verify_ics_roundtrip(tmp_path, years, len(infos))
            repaired = True
        os.replace(tmp_path, out_path)
        return infos, tier_counts, inv_report, rt_report, repaired
    finally:
        if os.path.exists(tmp_path):
            os.remove(tmp_path)


# ==============================================================================
# TRA CỨU NGÀY ĐẸP THEO VIỆC & TUỔI + BÁO CÁO README.MD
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
                continue  # loại ngày lục xung tuổi
            if info["chi_idx"] == (1 - birth_chi) % 12:
                age_note, bonus = " · Lục hợp tuổi", 6
            elif info["chi_idx"] in {(birth_chi + 4) % 12, (birth_chi + 8) % 12}:
                age_note, bonus = " · Tam hợp tuổi", 5
            elif info["chi_idx"] == (7 - birth_chi) % 12:
                age_note, bonus = " · Lục hại tuổi", -6
        hits.append((1 if st == "Rất tốt" else 0, info["score"] + bonus, age_note, info))
    hits.sort(key=lambda x: (-x[0], -x[1], x[3]["date"]))
    return [(h[3], h[2]) for h in hits[:limit]]


def write_readme_report(report_path, years, tier_counts, inv_report, rt_report, out_file):
    today_vn = datetime.now(timezone(timedelta(hours=7))).date()
    total = rt_report["events_parsed"]
    lines = [
        "# Lịch Âm & Lịch Vạn Niên Việt Nam (iPhone Calendar)",
        "",
        f"- **Phiên bản:** `v{VERSION}` (UTC+7, Ngọc Hạp Thông Thư)",
        f"- **Dải năm:** `{years[0]}–{years[-1]}` (`{total}` ngày, `{rt_report['file_bytes'] / 1024:.1f} KB`)",
        f"- **Tự kiểm:** {inv_report['full_months_checked']} tháng đầy đủ · {inv_report['dong_chi_ok']} kỳ Đông Chí · {inv_report['giao_thua_ok']} Giao Thừa · max dòng `{rt_report['max_line_bytes']}/75 bytes`",
        f"- **Cập nhật lúc:** `{datetime.now(timezone(timedelta(hours=7))).strftime('%Y-%m-%d %H:%M')} (UTC+7)`",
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
        ("dong-tho", "Động thổ / Khởi công"),
        ("xuat-hanh", "Xuất hành / Công tác"),
        ("khai-truong", "Khai trương / Ký kết"),
        ("cuoi-hoi", "Cưới hỏi / Ăn hỏi"),
    ]:
        picks = find_good_days(today_vn, 60, key, limit=5)
        lines.append(f"### {title}")
        if not picks:
            lines.append("- Chưa có ngày điểm cao trong 60 ngày tới.")
        else:
            for p, _ in picks:
                gio = p["gio_dai_cat"][0] if p["gio_dai_cat"] else p["gio_hoang_dao_full"][0]
                lines.append(
                    f"- **{p['date'].strftime('%d/%m/%Y')}** ({p['ld']}/{p['lm']} ÂL, {p['can_chi_day']}) — "
                    f"`{p['score']}/100` · {p['god_name']} · Trực {p['truc_name']} · "
                    f"Hỷ: {p['hy_than']}, Tài: {p['tai_than']} · Giờ: {gio}"
                )
        lines.append("")

    lines.extend(["## Mốc Tết & Tháng nhuận", "", "| Năm | Mùng 1 Tết (DL) |", "| :--- | :--- |"])
    for td, cc in inv_report["tet_dates"]:
        lines.append(f"| {cc} ({td[:4]}) | {td[8:]}/{td[5:7]}/{td[:4]} |")
    if inv_report["leap_months"]:
        lines.append("")
        lines.append("**Tháng nhuận:** " + ", ".join(f"{m} (từ {d[8:]}/{d[5:7]}/{d[:4]})" for d, m in inv_report["leap_months"]))
    lines.extend(["", f"Lấy link từ nút **Raw** của file `{out_file}` để đăng ký trên iPhone Calendar."])

    with open(report_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")


def main():
    global CUSTOM_LUNAR_EVENTS, CUSTOM_SOLAR_EVENTS, STAR_28_OFFSET
    parser = argparse.ArgumentParser(description="Lịch Âm & Vạn Niên Việt Nam Pro v3")
    parser.add_argument("--start", type=int, default=DEFAULT_START_YEAR)
    parser.add_argument("--end", type=int, default=DEFAULT_END_YEAR)
    parser.add_argument("--out", type=str, default=DEFAULT_OUTPUT_FILE)
    parser.add_argument("--rolling", action="store_true")
    parser.add_argument("--selftest", action="store_true")
    parser.add_argument("--report-md", type=str, default=None)
    parser.add_argument("--find-good", choices=list(TASK_ALIASES.keys()))
    parser.add_argument("--from", dest="from_date", type=str, default=None)
    parser.add_argument("--days", type=int, default=60)
    parser.add_argument("--birth-year", type=int, default=None)
    args = parser.parse_args()

    CUSTOM_LUNAR_EVENTS, CUSTOM_SOLAR_EVENTS, cfg_notes = sanitize_config(CUSTOM_LUNAR_EVENTS, CUSTOM_SOLAR_EVENTS)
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
            gio = p["gio_dai_cat"][0] if p["gio_dai_cat"] else p["gio_hoang_dao_full"][0]
            print(f"  {p['date']} ({p['weekday']}) | {p['ld']:2d}/{p['lm']:2d} ÂL | {p['can_chi_day']:9s} | "
                  f"{p['score']:2d}/100 | {p['god_name']:10s} | Trực {p['truc_name']:5s} | "
                  f"Hỷ:{p['hy_than']} Tài:{p['tai_than']} | {gio}{age_note}")
        return

    if args.rolling:
        cur_year = datetime.now(timezone(timedelta(hours=7))).year
        years = list(range(cur_year, cur_year + 10))
    else:
        if args.start > args.end:
            print("WARN | Tự sửa cấu hình: --start > --end, tự đảo thứ tự")
            args.start, args.end = args.end, args.start
        years = list(range(args.start, args.end + 1))

    if args.selftest:
        # 1. Self-heal byte repair test
        broken = (
            "\ufeffBEGIN:VCALENDAR\nVERSION:2.0\n"
            "SUMMARY:Kiểm\x07 thử dòng dài tiếng Việt có dấu vượt quá 75 byte UTF-8 để ép gập dòng tự động\n"
            "END:VCALENDAR\n"
        ).encode("utf-8")
        fixed = auto_repair_ics_bytes(broken).decode("utf-8")
        assert "\ufeff" not in fixed and "\x07" not in fixed
        assert "\n" not in fixed.replace("\r\n", "")
        assert max(len(l.encode("utf-8")) for l in fixed.split("\r\n")[:-1]) <= 75

        # 2. Config sanitization test
        fl, fs, notes = sanitize_config({(99, 1): "Sai ngày", (12, 8): "  Giỗ\x07 Ông  "}, "not-a-dict")
        assert fl == {(12, 8): "Giỗ Ông"} and fs == {} and len(notes) == 2

        # 3. Star 28 conflict auto-disable test
        off_bad, warn_bad = resolve_star_28_offset("2026-12-22", "Giác")  # T3 là Hỏa, Giác là Mộc -> phải cảnh báo
        assert off_bad is None and warn_bad is not None

        # 4. Full 10-year invariants + round-trip
        fd, tmp = tempfile.mkstemp(suffix=".ics")
        os.close(fd)
        try:
            _, counts, inv, rt, repaired = atomic_build_and_verify(years, tmp)
            print("OK | Self-Heal tests passed (BOM + CRLF + ctrl chars + UTF-8 fold + config + star28 conflict)")
            print(f"OK | Invariants: {inv}")
            print(f"OK | Round-trip: {rt} | auto_repaired={repaired}")
            print(f"OK | Tiers: {dict(counts)}")
        finally:
            if os.path.exists(tmp):
                os.remove(tmp)
        return

    _, tier_counts, inv_report, rt_report, repaired = atomic_build_and_verify(years, args.out)
    print(f"OK | File: {args.out} ({rt_report['file_bytes'] / 1024:.1f} KB, auto_repaired={repaired})")
    print(f"OK | Events: {rt_report['events_parsed']} | Max line: {rt_report['max_line_bytes']}/75 bytes")
    print(f"OK | Tiers: {dict(tier_counts)}")
    print(f"OK | Months checked: {inv_report['full_months_checked']} | Dong Chi: {inv_report['dong_chi_ok']} | Giao Thua: {inv_report['giao_thua_ok']}")
    print(f"OK | Leap months: {inv_report['leap_months']}")

    if args.report_md:
        write_readme_report(args.report_md, years, tier_counts, inv_report, rt_report, args.out)
        print(f"OK | Report Markdown: {args.report_md}")


if __name__ == "__main__":
    main()

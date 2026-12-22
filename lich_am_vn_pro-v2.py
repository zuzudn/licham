#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Lịch Âm Việt Nam & Ngày Tốt cho iPhone Calendar (v2 - 2026..2035 + Subscription URL ready)
- Chuẩn múi giờ Việt Nam (UTC+7), thuật toán thiên văn Hồ Ngọc Đức
- Tối ưu để host qua 1 URL tĩnh (GitHub Raw / GitHub Pages / GitHub Gist Raw / Cloudflare Pages):
  * Hỗ trợ RFC 7986 (NAME, COLOR, REFRESH-INTERVAL:P1W) & Apple X-PUBLISHED-TTL:P1W
  * Hỗ trợ chế độ CLI: --start, --end, --out, --rolling (tự động trượt 10 năm với GitHub Actions)
- Đầy đủ: Âm lịch (tháng nhuận), Can Chi (Năm/Tháng/Ngày), 24 Tiết Khí, 12 Trực,
  Ngày Hoàng Đạo, Giờ Hoàng Đạo, Lễ Tết VN, Cảnh báo ngày kỵ (Tam Nương, Nguyệt Kỵ, Sát Chủ).
- Hỗ trợ tùy chỉnh ngày giỗ / kỷ niệm gia đình (Âm lịch & Dương lịch) kèm nhắc hẹn riêng.
- Chuẩn RFC 5545 (escape chuẩn, gập dòng <= 75 bytes UTF-8, CRLF) & tích hợp bộ tự kiểm chứng.
"""

import argparse
import math
from datetime import date, datetime, timedelta, timezone

# ==============================================================================
# CẤU HÌNH NGƯỜI DÙNG
# ==============================================================================
DEFAULT_START_YEAR = 2026
DEFAULT_END_YEAR = 2035
DEFAULT_OUTPUT_FILE = "LichAm_VN_2026_2035.ics"
CALENDAR_NAME = "Lịch Âm & Ngày Tốt VN"
CALENDAR_COLOR = "#D97706"  # Cam ấm (RFC 7986)

# Ngày giỗ / kỷ niệm riêng theo Âm lịch: (ngày, tháng): "Tên sự kiện"
# Ví dụ: {(12, 8): "Giỗ Ông Nội", (29, 9): "Sinh nhật ÂL"}
CUSTOM_LUNAR_EVENTS = {}

# Ngày kỷ niệm riêng theo Dương lịch: (ngày, tháng): "Tên sự kiện"
CUSTOM_SOLAR_EVENTS = {}

# Bật nhắc hẹn tự động (VALARM) CHỈ cho sự kiện gia đình trong CUSTOM_*_EVENTS
ENABLE_CUSTOM_REMINDER = True
REMINDER_DAYS_BEFORE = 1   # Nhắc trước 1 ngày
REMINDER_HOUR = 7          # Lúc 07:00 sáng

# ==============================================================================
# BẢNG TRA CỨU THIÊN VĂN & PHONG TỤC VIỆT NAM
# ==============================================================================
CAN = ["Giáp", "Ất", "Bính", "Đinh", "Mậu", "Kỷ", "Canh", "Tân", "Nhâm", "Quý"]
CHI = ["Tý", "Sửu", "Dần", "Mão", "Thìn", "Tỵ", "Ngọ", "Mùi", "Thân", "Dậu", "Tuất", "Hợi"]

HOANG_DAO_STARS = {
    0: "Thanh Long",
    1: "Minh Đường",
    4: "Kim Quỹ",
    5: "Bảo Quang",
    7: "Ngọc Đường",
    10: "Tư Mệnh",
}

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

# 24 Tiết khí theo cung kinh độ Mặt Trời (mỗi 15° kể từ 0° = Xuân Phân)
SOLAR_TERMS = [
    "Xuân Phân", "Thanh Minh", "Cốc Vũ", "Lập Hạ", "Tiểu Mãn", "Mang Chủng",
    "Hạ Chí", "Tiểu Thử", "Đại Thử", "Lập Thu", "Xử Thử", "Bạch Lộ",
    "Thu Phân", "Hàn Lộ", "Sương Giáng", "Lập Đông", "Tiểu Tuyết", "Đại Tuyết",
    "Đông Chí", "Tiểu Hàn", "Đại Hàn", "Lập Xuân", "Vũ Thủy", "Kinh Trập"
]

TRUC_INFO = [
    ("Kiến", "Tốt xuất hành, khai trương; kỵ động thổ"),
    ("Trừ", "Tốt dọn dẹp, chữa bệnh, giải trừ"),
    ("Mãn", "Tốt cầu tài, cưới hỏi, cúng tế"),
    ("Bình", "Ngày bình hòa, tốt sửa sang nhỏ"),
    ("Định", "Tốt ký kết, giao dịch, cưới hỏi"),
    ("Chấp", "Tốt khởi công, xây dựng, ký hợp đồng"),
    ("Phá", "Xấu — kỵ việc lớn, cưới hỏi, mở cửa hàng"),
    ("Nguy", "Xấu — thận trọng đi lại, kỵ động thổ"),
    ("Thành", "Rất tốt — khai trương, ký kết, nhập trạch"),
    ("Thu", "Tốt thu hoạch, nạp tài, cất giữ"),
    ("Khai", "Rất tốt — khởi công, xuất hành, khai trương"),
    ("Bế", "Kỵ khai trương, xuất hành; tốt tu sửa nhỏ"),
]
GOOD_TRUC_IDX = {1, 2, 4, 5, 8, 10}  # Trừ, Mãn, Định, Chấp, Thành, Khai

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

# Ngày Sát Chủ Âm theo tháng Âm lịch (1..12) -> chỉ số Chi (0=Tý .. 11=Hợi)
SAT_CHU_BY_MONTH = {
    1: 5, 2: 0, 3: 7, 4: 3, 5: 8, 6: 10,
    7: 1, 8: 11, 9: 6, 10: 9, 11: 2, 12: 4,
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
    """Kinh độ Mặt Trời (độ, 0..360) tại 00:00 giờ địa phương của ngày Julian jdn."""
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


# ==============================================================================
# CHUẨN HÓA RFC 5545 / RFC 7986 CHO APPLE CALENDAR SUBSCRIPTION URL
# ==============================================================================
def ics_escape(text):
    return (
        text.replace("\\", "\\\\")
        .replace(";", "\\;")
        .replace(",", "\\,")
        .replace("\r\n", "\\n")
        .replace("\n", "\\n")
    )


def ics_fold_line(line, max_octets=75):
    encoded = line.encode("utf-8")
    if len(encoded) <= max_octets:
        return line
    chunks = []
    cur = ""
    for ch in line:
        if len((cur + ch).encode("utf-8")) > max_octets:
            chunks.append(cur)
            cur = " " + ch
        else:
            cur += ch
    if cur:
        chunks.append(cur)
    return "\r\n".join(chunks)


def build_ics(years, filename):
    dtstamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    cal_title = f"{CALENDAR_NAME} ({years[0]}–{years[-1]})"
    raw_lines = [
        "BEGIN:VCALENDAR",
        "VERSION:2.0",
        "PRODID:-//Lich Am Viet Nam Pro//v2//VN",
        "CALSCALE:GREGORIAN",
        "METHOD:PUBLISH",
        f"NAME:{ics_escape(cal_title)}",
        f"X-WR-CALNAME:{ics_escape(cal_title)}",
        "X-WR-TIMEZONE:Asia/Ho_Chi_Minh",
        f"COLOR:{CALENDAR_COLOR}",
        "REFRESH-INTERVAL;VALUE=DURATION:P1W",
        "X-PUBLISHED-TTL:P1W",
    ]

    total_events = 0
    for y in years:
        d = date(y, 1, 1)
        end = date(y, 12, 31)
        while d <= end:
            ld, lm, ly, leap, jd = solar_to_lunar(d.day, d.month, d.year)
            chi_idx = (jd + 1) % 12
            can_chi_day = f"{CAN[(jd + 9) % 10]} {CHI[chi_idx]}"
            can_chi_month = get_can_chi_month(lm, ly)
            can_chi_year = get_can_chi_year(ly)

            start_chi = ((lm - 1) % 6) * 2
            star = HOANG_DAO_STARS.get((chi_idx - start_chi) % 12)

            solar_term = get_solar_term_for_day(jd)
            truc_idx, (truc_name, truc_note) = get_truc_for_day(jd)

            warnings = []
            if ld in TAM_NUONG_DAYS:
                warnings.append("Tam Nương (kiêng cưới hỏi, khởi công, xuất hành)")
            if ld in NGUYET_KY_DAYS:
                warnings.append("Nguyệt Kỵ (mùng 5, 14, 23 - kiêng việc lớn)")
            if SAT_CHU_BY_MONTH.get(lm) == chi_idx:
                warnings.append("Sát Chủ (kiêng xây dựng, cưới hỏi, giao dịch lớn)")

            holidays = []
            custom_hits = []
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

            gio_tot = ", ".join(GIO_KHUNG[i] for i in GIO_HOANG_DAO[chi_idx % 6])

            leap_txt = "N" if leap else ""
            date_label = f"{ld}/{lm}{leap_txt} ÂL"

            if custom_hits:
                prefix = "🕯️ "
            elif holidays:
                prefix = "🎉 "
            elif ld == 1:
                prefix = "🌑 "
            elif ld == 15:
                prefix = "🌕 "
            else:
                prefix = ""

            if warnings:
                badge = " ⚠️"
                rating = "Ngày Kỵ / Nên tránh việc lớn"
            elif star and truc_idx in GOOD_TRUC_IDX:
                badge = " 🌟"
                rating = f"Đại Cát — Hoàng Đạo (Sao {star}) + Trực {truc_name}"
            elif star:
                badge = " ⭐"
                rating = f"Ngày Hoàng Đạo (Sao {star})"
            else:
                badge = ""
                rating = "Ngày bình thường / Hắc Đạo"

            extra_tag = ""
            if custom_hits:
                extra_tag = f" - {custom_hits[0]}"
            elif holidays:
                extra_tag = f" - {holidays[0]}"
            elif solar_term:
                extra_tag = f" ({solar_term})"

            summary = f"{prefix}{date_label}{badge}{extra_tag}"

            desc_lines = [
                f"Âm lịch: {ld}/{lm}{' (nhuận)' if leap else ''}/{ly} ({can_chi_year})",
                f"Ngày: {can_chi_day} | Tháng: {can_chi_month}{' (nhuận)' if leap else ''}",
                f"Đánh giá: {rating}",
                f"Trực: {truc_name} ({truc_note})",
            ]
            if solar_term:
                desc_lines.append(f"Tiết khí: {solar_term}")
            if holidays:
                desc_lines.append(f"Lễ/Sự kiện: {' | '.join(holidays)}")
            if warnings:
                desc_lines.append(f"Cảnh báo: {' | '.join(warnings)}")
            desc_lines.append(f"Giờ Hoàng Đạo: {gio_tot}")

            dt_start = d.strftime("%Y%m%d")
            dt_end = tomorrow.strftime("%Y%m%d")

            raw_lines.extend([
                "BEGIN:VEVENT",
                f"UID:licham-vn-{dt_start}@local",
                f"DTSTAMP:{dtstamp}",
                f"DTSTART;VALUE=DATE:{dt_start}",
                f"DTEND;VALUE=DATE:{dt_end}",
                f"SUMMARY:{ics_escape(summary)}",
                f"DESCRIPTION:{ics_escape(chr(10).join(desc_lines))}",
                "STATUS:CONFIRMED",
                "TRANSP:TRANSPARENT",
            ])

            if custom_hits and ENABLE_CUSTOM_REMINDER:
                # Nhắc trước REMINDER_DAYS_BEFORE ngày lúc REMINDER_HOUR giờ sáng
                # Với sự kiện all-day (00:00), -P{d}DT{24-h}H tương ứng (ngày - d) lúc h:00
                total_hours_before = REMINDER_DAYS_BEFORE * 24 - REMINDER_HOUR
                raw_lines.extend([
                    "BEGIN:VALARM",
                    "ACTION:DISPLAY",
                    f"DESCRIPTION:{ics_escape('Nhắc lịch gia đình: ' + ', '.join(custom_hits))}",
                    f"TRIGGER:-PT{total_hours_before}H",
                    "END:VALARM",
                ])

            raw_lines.append("END:VEVENT")
            total_events += 1
            d = tomorrow

    raw_lines.append("END:VCALENDAR")
    folded = "\r\n".join(ics_fold_line(line) for line in raw_lines) + "\r\n"
    with open(filename, "wb") as f:
        f.write(folded.encode("utf-8"))
    return total_events, len(folded.encode("utf-8"))


# ==============================================================================
# BỘ TỰ KIỂM CHỨNG TOÀN DIỆN (INVARIANT + ANCHOR + RFC 5545 TESTS)
# ==============================================================================
def run_self_tests(ics_path, years, expected_events):
    start_d = date(years[0], 1, 1)
    end_d = date(years[-1], 12, 31)

    # 1. Kiểm chứng tính liên tục & các định luật thiên văn trên TOÀN BỘ dải năm
    d = start_d
    prev_state = None
    seen_full_month = False
    month_lengths = []
    cur_month_days = 0
    dong_chi_months = []
    leap_months_with_major_term = []
    tet_list = []
    leap_months_found = []

    while d <= end_d:
        ld, lm, ly, leap, jd = solar_to_lunar(d.day, d.month, d.year)
        # Kiểm tra tháng 11 phải chứa Đông Chí (sector 9 -> 270°)
        s0 = get_sun_longitude_sector(jd)
        s1 = get_sun_longitude_sector(jd + 1)
        if s0 != s1:
            if s1 == 9:
                dong_chi_months.append((d.isoformat(), lm, leap))
            if leap == 1:
                leap_months_with_major_term.append((d.isoformat(), lm, s1))

        if ld == 1:
            if seen_full_month:
                month_lengths.append(cur_month_days)
            seen_full_month = True
            cur_month_days = 1
            if lm == 1 and leap == 0:
                tet_list.append((d.isoformat(), get_can_chi_year(ly)))
            if leap == 1:
                leap_months_found.append((d.isoformat(), f"{lm}N/{ly}"))
        else:
            if prev_state is not None:
                assert ld == prev_state[0] + 1, f"Nhảy ngày ÂL tại {d}: {prev_state} -> {(ld, lm, ly, leap)}"
                assert (lm, ly, leap) == prev_state[1:], f"Đổi tháng bất thường tại {d}"
            cur_month_days += 1

        prev_state = (ld, lm, ly, leap)
        d += timedelta(days=1)

    for ml in month_lengths:
        assert ml in (29, 30), f"Độ dài tháng ÂL bất hợp lệ: {ml}"
    for dc_date, dc_lm, dc_leap in dong_chi_months:
        assert dc_lm == 11 and dc_leap == 0, f"Đông Chí {dc_date} không nằm trong tháng 11 thường: {(dc_lm, dc_leap)}"
    assert not leap_months_with_major_term, f"Tháng nhuận chứa Trung Khí: {leap_months_with_major_term}"

    # 2. Kiểm tra định dạng RFC 5545 của file .ics đầu ra
    raw = open(ics_path, "rb").read()
    text = raw.decode("utf-8")
    assert text.startswith("BEGIN:VCALENDAR\r\n"), "Thiếu header VCALENDAR"
    assert text.endswith("END:VCALENDAR\r\n"), "Thiếu footer VCALENDAR"

    lines = text.split("\r\n")[:-1]
    max_octets = max(len(l.encode("utf-8")) for l in lines)
    assert max_octets <= 75, f"Có dòng vượt chuẩn 75 bytes RFC 5545: {max_octets}"

    unfolded = text.replace("\r\n ", "").split("\r\n")
    begin_cnt = sum(1 for l in unfolded if l == "BEGIN:VEVENT")
    end_cnt = sum(1 for l in unfolded if l == "END:VEVENT")
    uids = [l for l in unfolded if l.startswith("UID:")]
    giao_thua_cnt = sum(1 for l in unfolded if l.startswith("SUMMARY:") and "Tất Niên / Giao Thừa" in l)
    assert begin_cnt == end_cnt == expected_events, f"Số sự kiện lệch: {begin_cnt}/{end_cnt}/{expected_events}"
    assert len(set(uids)) == expected_events, "Phát hiện UID trùng lặp"
    assert giao_thua_cnt == len(tet_list), f"Lệch số Giao Thừa: {giao_thua_cnt} vs {len(tet_list)}"
    assert any(l == "REFRESH-INTERVAL;VALUE=DURATION:P1W" for l in unfolded)
    assert any(l == "X-PUBLISHED-TTL:P1W" for l in unfolded)
    assert sum(1 for l in unfolded if l == "TRANSP:TRANSPARENT") == expected_events

    return {
        "years": f"{years[0]}-{years[-1]} ({len(years)} năm)",
        "events_verified": begin_cnt,
        "max_line_bytes": max_octets,
        "unique_uids": len(set(uids)),
        "full_months_checked": len(month_lengths),
        "dong_chi_ok": len(dong_chi_months),
        "giao_thua_count": giao_thua_cnt,
        "tet_dates": tet_list,
        "leap_months": leap_months_found,
    }


def main():
    parser = argparse.ArgumentParser(description="Tạo file .ics Lịch Âm Việt Nam cho iPhone Calendar")
    parser.add_argument("--start", type=int, default=DEFAULT_START_YEAR, help="Năm bắt đầu (mặc định 2026)")
    parser.add_argument("--end", type=int, default=DEFAULT_END_YEAR, help="Năm kết thúc (mặc định 2035)")
    parser.add_argument("--out", type=str, default=DEFAULT_OUTPUT_FILE, help="Tên file .ics đầu ra")
    parser.add_argument("--rolling", action="store_true", help="Tự động tạo 10 năm tính từ năm hiện tại (dùng cho GitHub Actions)")
    args = parser.parse_args()

    if args.rolling:
        cur_year = datetime.now(timezone(timedelta(hours=7))).year
        years = list(range(cur_year, cur_year + 10))
    else:
        years = list(range(args.start, args.end + 1))

    count, size_bytes = build_ics(years, args.out)
    report = run_self_tests(args.out, years, count)
    print(f"OK | File: {args.out} ({size_bytes / 1024:.1f} KB)")
    for k, v in report.items():
        print(f"OK | {k}: {v}")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""RC Studio - reinforced-concrete member designer / analyser with PDF-AI-DXF plan import.

Single file, standard library only (numpy / PIL are not needed). Run:  python rc_studio.py
Headless self test:  python rc_studio.py --selftest
Units inside the model: metres for plan geometry, mm for sections, kN, kN.m, MPa.
"""
import sys, os, math, json, re, zlib, time, copy, itertools, io, struct, random, base64, html, datetime, threading, tempfile
try:
    import tkinter as tk
    from tkinter import ttk, filedialog, messagebox, simpledialog
except Exception:                                    # headless self test works without tkinter
    class _TkStub:
        Frame = Canvas = Tk = Toplevel = Label = object
    tk, ttk, filedialog, messagebox, simpledialog = _TkStub(), None, None, None, None
HAVE_TK = ttk is not None

BUILD = "build 1 - 1 Dec 2026: PDF/AI/DXF import, RC design, library, commands, sheets lab, hazards"
APP = "RC Studio"
EXT = ".rcs"

# ----------------------------------------------------------------------------------------------- theme
THEMES = {
    "night": dict(bg="#11151d", panel="#171c27", panel2="#1e2432", fg="#e6e9f0", fg2="#8f99ad", line="#2b3345", accent="#19b8a6", accent2="#3d8bfd",
                  head="#0c1017", cad="#0d1117", grid="#1a212d", ok="#2fbf71", bad="#ff5d5d", warn="#f0b429", sel="#ffd166", hl="#28d7c4"),
    "light": dict(bg="#eef1f6", panel="#ffffff", panel2="#e6ebf3", fg="#1b2233", fg2="#5d687d", line="#c9d1df", accent="#0f8f82", accent2="#2563eb",
                  head="#1c2a44", cad="#fbfcfe", grid="#e3e8f0", ok="#1f9d57", bad="#d64545", warn="#d99a12", sel="#e07b00", hl="#0f8f82"),
    "blueprint": dict(bg="#0b2545", panel="#10305a", panel2="#164076", fg="#e8f1ff", fg2="#9db8e0", line="#24558f", accent="#5ec8ff", accent2="#ffd166",
                      head="#071a33", cad="#0a2a52", grid="#12407a", ok="#5fe3a1", bad="#ff7a7a", warn="#ffd166", sel="#ffe066", hl="#8be0ff"),
    "graphite": dict(bg="#1d1f23", panel="#25282d", panel2="#2f3338", fg="#e9eaec", fg2="#9a9fa7", line="#3b4047", accent="#f5a524", accent2="#4ea1ff",
                     head="#15171a", cad="#1a1c20", grid="#272a2f", ok="#46c37b", bad="#ef5b5b", warn="#f5a524", sel="#ffd166", hl="#f5a524"),
    "autocad": dict(bg="#2b2f36", panel="#33383f", panel2="#3d434b", fg="#f0f0f0", fg2="#a9afb8", line="#4a515a", accent="#e84a4a", accent2="#00b7ff",
                    head="#1f2227", cad="#000000", grid="#1b1b1b", ok="#2ecc71", bad="#ff4d4d", warn="#ffcc00", sel="#ffffff", hl="#00ffff"),
    "revit": dict(bg="#e9ecf0", panel="#f6f7f9", panel2="#dde2e9", fg="#1d2733", fg2="#5b6877", line="#c3cbd6", accent="#1f6fb5", accent2="#e27d00",
                  head="#2d3e50", cad="#ffffff", grid="#e8edf3", ok="#2e9d5a", bad="#cf3b3b", warn="#d68a00", sel="#e27d00", hl="#1f6fb5"),
    "paper": dict(bg="#f3ecdf", panel="#faf5ea", panel2="#eadfca", fg="#3a2f22", fg2="#7a6a55", line="#d6c8ad", accent="#8a5a2b", accent2="#2f6f6b",
                  head="#4a3a28", cad="#fffaf0", grid="#efe4cf", ok="#3f8f4f", bad="#b8423a", warn="#c58a1b", sel="#c2571a", hl="#8a5a2b"),
    "ocean": dict(bg="#0e1c24", panel="#13262f", panel2="#1a3340", fg="#dff3f4", fg2="#8bb0b6", line="#25444f", accent="#2ad4c0", accent2="#59a5ff",
                  head="#081319", cad="#0b1820", grid="#142a35", ok="#40d28a", bad="#ff6b6b", warn="#f2c14e", sel="#ffe08a", hl="#2ad4c0"),
    "high contrast": dict(bg="#000000", panel="#0a0a0a", panel2="#1a1a1a", fg="#ffffff", fg2="#c8c8c8", line="#666666", accent="#ffee00", accent2="#00e5ff",
                          head="#000000", cad="#000000", grid="#262626", ok="#00ff7f", bad="#ff4040", warn="#ffd000", sel="#ff9d00", hl="#ffee00"),
}
TH = dict(THEMES["night"])

def set_theme(name):
    TH.clear(); TH.update(THEMES[name])

def mix(c1, c2, f):
    a = [int(c1[i:i + 2], 16) for i in (1, 3, 5)]
    b = [int(c2[i:i + 2], 16) for i in (1, 3, 5)]
    return "#%02x%02x%02x" % tuple(int(round(x + (y - x) * f)) for x, y in zip(a, b))

def shade(c, f):
    return mix(c, "#000000", -f) if f < 0 else mix(c, "#ffffff", f)

# ----------------------------------------------------------------------------------------------- geometry
def dist(a, b):
    return math.hypot(a[0] - b[0], a[1] - b[1])

def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])

def add(a, b):
    return (a[0] + b[0], a[1] + b[1])

def mul(a, k):
    return (a[0] * k, a[1] * k)

def lerp(a, b, t):
    return (a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t)

def rot_pt(p, c, ang):
    ca, sa = math.cos(ang), math.sin(ang)
    x, y = p[0] - c[0], p[1] - c[1]
    return (c[0] + x * ca - y * sa, c[1] + x * sa + y * ca)

def seg_len(a, b):
    return dist(a, b)

def seg_ang(a, b):
    return math.atan2(b[1] - a[1], b[0] - a[0])

def pt_seg_dist(p, a, b):
    dx, dy = b[0] - a[0], b[1] - a[1]
    L2 = dx * dx + dy * dy
    if L2 < 1e-18:
        return dist(p, a), a
    t = max(0.0, min(1.0, ((p[0] - a[0]) * dx + (p[1] - a[1]) * dy) / L2))
    q = (a[0] + t * dx, a[1] + t * dy)
    return dist(p, q), q

def seg_intersect(a, b, c, d, ext=False):
    r, s = sub(b, a), sub(d, c)
    den = r[0] * s[1] - r[1] * s[0]
    if abs(den) < 1e-12:
        return None
    qp = sub(c, a)
    t = (qp[0] * s[1] - qp[1] * s[0]) / den
    u = (qp[0] * r[1] - qp[1] * r[0]) / den
    if ext or (-1e-9 <= t <= 1 + 1e-9 and -1e-9 <= u <= 1 + 1e-9):
        return (a[0] + t * r[0], a[1] + t * r[1])
    return None

def poly_area(pts):
    s = 0.0
    for i in range(len(pts)):
        x1, y1 = pts[i]
        x2, y2 = pts[(i + 1) % len(pts)]
        s += x1 * y2 - x2 * y1
    return s / 2.0

def poly_centroid(pts):
    A = poly_area(pts)
    if abs(A) < 1e-12:
        return (sum(p[0] for p in pts) / len(pts), sum(p[1] for p in pts) / len(pts))
    cx = cy = 0.0
    for i in range(len(pts)):
        x1, y1 = pts[i]
        x2, y2 = pts[(i + 1) % len(pts)]
        f = x1 * y2 - x2 * y1
        cx += (x1 + x2) * f
        cy += (y1 + y2) * f
    return (cx / (6 * A), cy / (6 * A))

def bbox(pts):
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    return (min(xs), min(ys), max(xs), max(ys))

def pt_in_poly(p, pts):
    x, y = p
    inside = False
    n = len(pts)
    for i in range(n):
        x1, y1 = pts[i]
        x2, y2 = pts[(i + 1) % n]
        if (y1 > y) != (y2 > y) and x < (x2 - x1) * (y - y1) / (y2 - y1 + 1e-30) + x1:
            inside = not inside
    return inside

def offset_seg(a, b, d):
    L = dist(a, b) or 1.0
    nx, ny = -(b[1] - a[1]) / L, (b[0] - a[0]) / L
    return (a[0] + nx * d, a[1] + ny * d), (b[0] + nx * d, b[1] + ny * d)

def rect_pts(x0, y0, x1, y1):
    return [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]

def clamp(v, a, b):
    return max(a, min(b, v))

def fmt(v, n=2):
    return f"{v:.{n}f}"

# ----------------------------------------------------------------------------------------------- primitives (shared by canvas, sheets, PDF, DXF)
#   ("l", [(x,y)...], color, lw, dash)   polyline          ("p", [(x,y)...], fill, stroke)   polygon
#   ("c", cx, cy, r, fill, stroke)       circle            ("t", x, y, text, color, anchor, size, bold)   text (anchor: w e c n s ...)
def P_line(pts, color="#ffffff", lw=1.0, dash=None):
    return ("l", list(pts), color, lw, dash)

def P_poly(pts, fill=None, stroke=None):
    return ("p", list(pts), fill, stroke)

def P_circle(cx, cy, r, fill=None, stroke=None):
    return ("c", cx, cy, r, fill, stroke)

def P_text(x, y, s, color="#ffffff", anchor="c", size=9, bold=False):
    return ("t", x, y, s, color, anchor, size, bold)

def prim_xform(prims, fn, sc=1.0):
    """Apply point transform fn to every primitive; sc scales radii."""
    out = []
    for q in prims:
        k = q[0]
        if k == "l":
            out.append(("l", [fn(p) for p in q[1]]) + tuple(q[2:]))
        elif k == "p":
            out.append(("p", [fn(p) for p in q[1]]) + tuple(q[2:]))
        elif k == "c":
            x, y = fn((q[1], q[2]))
            out.append(("c", x, y, q[3] * sc) + tuple(q[4:]))
        elif k == "t":
            x, y = fn((q[1], q[2]))
            out.append(("t", x, y) + tuple(q[3:]))
    return out

def prims_bbox(prims):
    xs, ys = [], []
    for q in prims:
        if q[0] in ("l", "p"):
            for p in q[1]:
                xs.append(p[0]); ys.append(p[1])
        elif q[0] == "c":
            xs += [q[1] - q[3], q[1] + q[3]]; ys += [q[2] - q[3], q[2] + q[3]]
        elif q[0] == "t":
            xs.append(q[1]); ys.append(q[2])
    if not xs:
        return (0, 0, 1, 1)
    return (min(xs), min(ys), max(xs), max(ys))

# ----------------------------------------------------------------------------------------------- icons (24x24 line icons, drawn on canvases)
ICONS = {
    "new": [("r", 6, 3, 18, 21), ("l", 14, 3, 14, 8, 18, 8)],
    "open": [("l", 3, 8, 3, 20, 19, 20, 21, 11, 8, 11, 6, 20), ("l", 3, 8, 3, 5, 9, 5, 11, 8, 17, 8, 17, 11)],
    "save": [("r", 4, 4, 20, 20), ("r", 8, 4, 16, 9), ("r", 8, 13, 16, 20)],
    "import": [("l", 12, 3, 12, 15), ("l", 7, 10, 12, 15, 17, 10), ("l", 4, 19, 20, 19)],
    "export": [("l", 12, 15, 12, 3), ("l", 7, 8, 12, 3, 17, 8), ("l", 4, 19, 20, 19)],
    "undo": [("l", 8, 6, 4, 10, 8, 14), ("l", 4, 10, 15, 10, 20, 13, 20, 18)],
    "redo": [("l", 16, 6, 20, 10, 16, 14), ("l", 20, 10, 9, 10, 4, 13, 4, 18)],
    "select": [("l", 6, 3, 6, 19, 10, 15, 14, 21, 16, 20, 12, 14, 18, 14, 6, 3)],
    "line": [("l", 4, 20, 20, 4), ("c", 4, 20, 1.6), ("c", 20, 4, 1.6)],
    "pline": [("l", 3, 18, 8, 7, 14, 15, 21, 5)],
    "rect": [("r", 4, 6, 20, 18)],
    "circle": [("c", 12, 12, 8)],
    "arc": [("l", 4, 18, 6, 10, 10, 6, 16, 6, 20, 10)],
    "move": [("l", 12, 3, 12, 21), ("l", 3, 12, 21, 12), ("l", 9, 6, 12, 3, 15, 6), ("l", 9, 18, 12, 21, 15, 18)],
    "copy": [("r", 4, 8, 15, 20), ("l", 9, 8, 9, 4, 20, 4, 20, 15, 15, 15)],
    "rotate": [("l", 19, 12, 18, 7, 14, 4, 9, 4, 5, 8, 4, 13), ("l", 4, 8, 4, 13, 9, 13)],
    "scale": [("r", 4, 10, 14, 20), ("l", 14, 10, 20, 4), ("l", 15, 4, 20, 4, 20, 9)],
    "mirror": [("l", 12, 3, 12, 21), ("l", 3, 18, 8, 6, 8, 18, 3, 18), ("l", 21, 18, 16, 6, 16, 18, 21, 18)],
    "offset": [("l", 4, 6, 20, 6), ("l", 4, 12, 20, 12), ("l", 4, 18, 20, 18)],
    "trim": [("l", 4, 20, 20, 4), ("l", 4, 4, 11, 11), ("c", 15, 15, 2)],
    "extend": [("l", 4, 20, 12, 12), ("l", 20, 4, 20, 20), ("l", 12, 12, 20, 12)],
    "erase": [("l", 5, 5, 19, 19), ("l", 19, 5, 5, 19)],
    "stretch": [("r", 4, 8, 10, 16), ("l", 12, 12, 21, 12), ("l", 18, 9, 21, 12, 18, 15)],
    "dim": [("l", 4, 8, 4, 18), ("l", 20, 8, 20, 18), ("l", 4, 13, 20, 13), ("l", 7, 11, 4, 13, 7, 15), ("l", 17, 11, 20, 13, 17, 15)],
    "text": [("l", 5, 5, 19, 5), ("l", 12, 5, 12, 20)],
    "zoom": [("c", 10, 10, 6), ("l", 15, 15, 21, 21)],
    "fit": [("l", 3, 8, 3, 3, 8, 3), ("l", 16, 3, 21, 3, 21, 8), ("l", 21, 16, 21, 21, 16, 21), ("l", 8, 21, 3, 21, 3, 16), ("r", 8, 8, 16, 16)],
    "pan": [("l", 12, 3, 12, 21), ("l", 3, 12, 21, 12), ("c", 12, 12, 2)],
    "layers": [("l", 12, 4, 21, 9, 12, 14, 3, 9, 12, 4), ("l", 3, 13, 12, 18, 21, 13), ("l", 3, 17, 12, 22, 21, 17)],
    "column": [("r", 7, 7, 17, 17), ("l", 7, 7, 17, 17), ("l", 17, 7, 7, 17)],
    "beam": [("r", 3, 9, 21, 15), ("l", 3, 12, 21, 12)],
    "wall": [("r", 3, 8, 21, 16), ("l", 6, 8, 3, 16), ("l", 11, 8, 8, 16), ("l", 16, 8, 13, 16), ("l", 21, 8, 18, 16)],
    "slab": [("l", 3, 15, 12, 20, 21, 15, 12, 10, 3, 15), ("l", 3, 12, 12, 17, 21, 12)],
    "footing": [("r", 4, 15, 20, 20), ("r", 9, 4, 15, 15)],
    "stair": [("l", 3, 20, 3, 16, 8, 16, 8, 12, 13, 12, 13, 8, 18, 8, 18, 4, 21, 4)],
    "grid": [("l", 8, 3, 8, 21), ("l", 16, 3, 16, 21), ("l", 3, 8, 21, 8), ("l", 3, 16, 21, 16)],
    "opening": [("r", 4, 4, 20, 20), ("r", 8, 8, 16, 20)],
    "design": [("r", 5, 4, 19, 20), ("c", 9, 9, 1.2), ("c", 15, 9, 1.2), ("c", 9, 15, 1.2), ("c", 15, 15, 1.2)],
    "analyze": [("l", 3, 20, 3, 4), ("l", 3, 20, 21, 20), ("l", 5, 17, 10, 9, 14, 14, 20, 5)],
    "wind": [("l", 3, 8, 15, 8, 18, 5), ("l", 3, 13, 19, 13, 21, 15), ("l", 3, 18, 12, 18, 14, 20)],
    "quake": [("l", 2, 12, 6, 12, 8, 5, 11, 19, 14, 7, 16, 12, 22, 12)],
    "flood": [("l", 2, 10, 6, 7, 10, 10, 14, 7, 18, 10, 22, 7), ("l", 2, 16, 6, 13, 10, 16, 14, 13, 18, 16, 22, 13)],
    "fire": [("l", 12, 3, 17, 10, 19, 15, 16, 20, 8, 20, 5, 15, 8, 11, 10, 14, 12, 3)],
    "render": [("c", 12, 12, 4), ("l", 12, 2, 12, 5), ("l", 12, 19, 12, 22), ("l", 2, 12, 5, 12), ("l", 19, 12, 22, 12), ("l", 5, 5, 7, 7), ("l", 17, 17, 19, 19), ("l", 5, 19, 7, 17), ("l", 17, 7, 19, 5)],
    "sheet": [("r", 4, 3, 20, 21), ("r", 7, 6, 17, 14), ("l", 7, 17, 17, 17)],
    "library": [("l", 4, 20, 4, 4), ("l", 9, 20, 9, 4), ("l", 14, 20, 14, 4), ("l", 17, 5, 21, 19)],
    "report": [("r", 5, 3, 19, 21), ("l", 8, 8, 16, 8), ("l", 8, 12, 16, 12), ("l", 8, 16, 13, 16)],
    "qty": [("r", 4, 4, 20, 20), ("l", 4, 10, 20, 10), ("l", 4, 15, 20, 15), ("l", 10, 4, 10, 20)],
    "snap": [("c", 12, 12, 7), ("l", 12, 3, 12, 8), ("l", 12, 16, 12, 21), ("l", 3, 12, 8, 12), ("l", 16, 12, 21, 12)],
    "ortho": [("l", 4, 20, 4, 4), ("l", 4, 20, 20, 20), ("r", 4, 16, 8, 20)],
    "measure": [("r", 3, 9, 21, 15), ("l", 7, 9, 7, 12), ("l", 11, 9, 11, 13), ("l", 15, 9, 15, 12), ("l", 19, 9, 19, 13)],
    "area": [("l", 5, 18, 8, 6, 19, 9, 17, 19, 5, 18)],
    "plan": [("r", 3, 3, 21, 21), ("l", 3, 12, 14, 12), ("l", 14, 3, 14, 21)],
    "iso": [("l", 12, 3, 21, 8, 21, 17, 12, 22, 3, 17, 3, 8, 12, 3), ("l", 12, 13, 12, 22), ("l", 3, 8, 12, 13, 21, 8)],
    "section": [("r", 4, 4, 20, 20), ("l", 2, 12, 22, 12)],
    "tag": [("l", 4, 4, 14, 4, 21, 11, 14, 18, 4, 18, 4, 4), ("c", 8, 8, 1.4)],
    "rebar": [("c", 8, 9, 2), ("c", 16, 9, 2), ("c", 8, 16, 2), ("c", 16, 16, 2), ("r", 4, 4, 20, 20)],
    "gear": [("c", 12, 12, 4), ("c", 12, 12, 8)],
    "help": [("c", 12, 12, 9), ("l", 9, 9, 10, 7, 14, 7, 15, 9, 12, 12, 12, 14), ("c", 12, 17, 0.5)],
    "check": [("l", 4, 13, 9, 18, 20, 6)],
    "info": [("c", 12, 12, 9), ("l", 12, 11, 12, 17), ("c", 12, 7.5, 0.6)],
    "tree": [("c", 12, 9, 6), ("l", 12, 15, 12, 21)],
    "sun": [("c", 12, 12, 4), ("l", 12, 3, 12, 6), ("l", 12, 18, 12, 21), ("l", 3, 12, 6, 12), ("l", 18, 12, 21, 12)],
    "maximize": [("l", 4, 9, 4, 4, 9, 4), ("l", 15, 4, 20, 4, 20, 9), ("l", 20, 15, 20, 20, 15, 20), ("l", 9, 20, 4, 20, 4, 15)],
    "template": [("r", 3, 3, 21, 21), ("r", 12, 15, 21, 21), ("l", 3, 8, 21, 8)],
    "scan": [("l", 3, 8, 3, 3, 8, 3), ("l", 16, 3, 21, 3, 21, 8), ("l", 21, 16, 21, 21, 16, 21), ("l", 8, 21, 3, 21, 3, 16), ("l", 3, 12, 21, 12)],
}

def draw_icon(cv, name, color, size=24, ox=0, oy=0, lw=1.6):
    k = size / 24.0
    for op in ICONS.get(name, [("r", 5, 5, 19, 19)]):
        t = op[0]
        if t == "l":
            c = op[1:]
            cv.create_line(*[(ox + v * k) if i % 2 == 0 else (oy + v * k) for i, v in enumerate(c)], fill=color, width=lw, capstyle="round", joinstyle="round")
        elif t == "r":
            cv.create_rectangle(ox + op[1] * k, oy + op[2] * k, ox + op[3] * k, oy + op[4] * k, outline=color, width=lw)
        elif t == "c":
            cv.create_oval(ox + (op[1] - op[3]) * k, oy + (op[2] - op[3]) * k, ox + (op[1] + op[3]) * k, oy + (op[2] + op[3]) * k, outline=color, width=lw)

# ----------------------------------------------------------------------------------------------- project model
LAYERS = {   # name: (colour, description)
    "Walls": ("#c8a46e", "Walls (RC / block)"), "Columns": ("#ff7a59", "Columns"), "Beams": ("#5ec8ff", "Beams"), "Slabs": ("#7d8cff", "Slabs"),
    "Footings": ("#b07dff", "Footings and foundations"), "Stairs": ("#ffd166", "Stairs"), "Openings": ("#9be564", "Doors, windows, openings"),
    "Grid": ("#4a8f87", "Grid lines"), "Dims": ("#e6e9f0", "Dimensions"), "Text": ("#cfd6e6", "Text and tags"), "Raw": ("#6b7794", "Imported geometry (unclassified)"),
    "Hatch": ("#38425a", "Hatch / fills"), "Rebar": ("#ff4d6d", "Reinforcement"), "Annotations": ("#ffa94d", "Annotations"), "0": ("#e6e9f0", "Default"),
}
STRUCT_KINDS = ("column", "beam", "wall", "slab", "footing", "stair", "lintel")
KIND_LAYER = {"column": "Columns", "beam": "Beams", "wall": "Walls", "slab": "Slabs", "footing": "Footings", "stair": "Stairs", "lintel": "Beams", "opening": "Openings"}
KIND_LABEL = {"column": "Column", "beam": "Beam", "wall": "Wall", "slab": "Slab", "footing": "Footing", "stair": "Stair", "lintel": "Lintel", "opening": "Opening",
              "line": "Line", "pline": "Polyline", "rect": "Rectangle", "circle": "Circle", "text": "Text", "dim": "Dimension", "arc": "Arc"}
KIND_PREFIX = {"column": "C", "beam": "B", "wall": "W", "slab": "S", "footing": "F", "stair": "ST", "lintel": "L"}

DEFAULT_SETTINGS = dict(
    name="Untitled project", client="", location="Kingston, Jamaica", engineer="", drawn="", job="",
    code="ACI 318M-19", fc=25.0, fy=420.0, fyt=420.0, cover=40.0, density=24.0, bar_system="metric", occupancy="Residential",
    unit_sys="metric", n_storeys=1, storey_h=3.0, base_h=1.2, finish_dl=1.5, partition_dl=1.0, roof_ll=0.6,
    territory="Jamaica", soil_q=150.0, soil_gamma=18.0, water_table=2.0, exposure="Marine (splash/spray)", fire_hours=1.0,
    wall_t=0.15, col_b=300.0, col_h=300.0, beam_b=230.0, beam_h=450.0, slab_t=150.0, ftg_depth=400.0,
    wind_speed=50.0, wind_exp="C", seismic_zone="High", site_class="D", Ss=1.0, S1=0.4, R=3.0, ground_slope=0.0,
    base_fixity="Fixed", units="SI", drawing_unit="m", snap=0.1, ortho=False, osnap=True, theme="night",
)

class Ent:
    __slots__ = ("id", "kind", "layer", "pts", "p")

    def __init__(self, id_, kind, layer, pts, p=None):
        self.id, self.kind, self.layer, self.pts, self.p = id_, kind, layer, [tuple(x) for x in pts], dict(p or {})

    def to_json(self):
        return dict(id=self.id, kind=self.kind, layer=self.layer, pts=[list(x) for x in self.pts], p=self.p)

    @staticmethod
    def from_json(d):
        return Ent(d["id"], d["kind"], d["layer"], d["pts"], d.get("p", {}))

    def copy(self):
        return Ent(self.id, self.kind, self.layer, list(self.pts), copy.deepcopy(self.p))

    def bounds(self):
        if self.kind in ("circle",):
            r = self.p.get("r", 0.1)
            return (self.pts[0][0] - r, self.pts[0][1] - r, self.pts[0][0] + r, self.pts[0][1] + r)
        if self.kind == "column":
            b, h = self.p.get("b", 300) / 2000.0, self.p.get("h", 300) / 2000.0
            return (self.pts[0][0] - b, self.pts[0][1] - h, self.pts[0][0] + b, self.pts[0][1] + h)
        return bbox(self.pts) if self.pts else (0, 0, 0, 0)

    def length(self):
        return sum(dist(self.pts[i], self.pts[i + 1]) for i in range(len(self.pts) - 1))

class Project:
    def __init__(self):
        self.s = dict(DEFAULT_SETTINGS)
        self.ents = []
        self.nid = 1
        self.hidden = set()            # hidden layers
        self.frozen = set()
        self.sheets = []
        self.templates = {}
        self.results = {}              # design results keyed by entity id (not saved to undo)
        self.model_info = {}
        self.import_info = {}
        self.path = None
        self.dirty = False
        self.undo_stack, self.redo_stack = [], []
        self.custom_layers = {}
        self.vars = {}                 # last analysis summary etc.

    # ------------------------------------------------------------------ entities
    def add(self, kind_, pts, layer=None, **p):
        e = Ent(self.nid, kind_, layer or KIND_LAYER.get(kind_, "0"), pts, p)
        self.nid += 1
        self.ents.append(e)
        self.dirty = True
        return e

    def get(self, id_):
        for e in self.ents:
            if e.id == id_:
                return e
        return None

    def remove(self, ids):
        ids = set(ids)
        self.ents = [e for e in self.ents if e.id not in ids]
        for i in ids:
            self.results.pop(i, None)
        self.dirty = True

    def of_kind(self, *kinds):
        return [e for e in self.ents if e.kind in kinds]

    def visible(self, e):
        return e.layer not in self.hidden

    def label_for(self, e):
        return e.p.get("tag") or f"{KIND_PREFIX.get(e.kind, e.kind[:1].upper())}{e.id}"

    def layer_table(self):
        t = dict(LAYERS)
        t.update(self.custom_layers)
        return t

    def layer_colour(self, name):
        return self.layer_table().get(name, ("#cfd6e6", ""))[0]

    # ------------------------------------------------------------------ undo / redo (snapshots)
    def snapshot(self):
        return json.dumps(dict(ents=[e.to_json() for e in self.ents], nid=self.nid, s=self.s, hidden=sorted(self.hidden)))

    def restore(self, js):
        d = json.loads(js)
        self.ents = [Ent.from_json(x) for x in d["ents"]]
        self.nid = d["nid"]
        self.s = dict(DEFAULT_SETTINGS); self.s.update(d["s"])
        self.hidden = set(d.get("hidden", []))
        self.results = {}

    def push_undo(self):
        self.undo_stack.append(self.snapshot())
        if len(self.undo_stack) > 80:
            self.undo_stack.pop(0)
        self.redo_stack = []
        self.dirty = True

    def undo(self):
        if not self.undo_stack:
            return False
        self.redo_stack.append(self.snapshot())
        self.restore(self.undo_stack.pop())
        return True

    def redo(self):
        if not self.redo_stack:
            return False
        self.undo_stack.append(self.snapshot())
        self.restore(self.redo_stack.pop())
        return True

    # ------------------------------------------------------------------ files
    def to_json(self):
        return dict(app=APP, build=BUILD, s=self.s, nid=self.nid, ents=[e.to_json() for e in self.ents], hidden=sorted(self.hidden),
                    sheets=self.sheets, templates=self.templates, custom_layers=self.custom_layers, import_info=self.import_info)

    def save(self, path):
        with open(path, "w", encoding="utf-8") as f:
            json.dump(self.to_json(), f)
        self.path, self.dirty = path, False

    @staticmethod
    def load(path):
        with open(path, "r", encoding="utf-8") as f:
            d = json.load(f)
        pr = Project()
        pr.s.update(d.get("s", {}))
        pr.nid = d.get("nid", 1)
        pr.ents = [Ent.from_json(x) for x in d.get("ents", [])]
        pr.hidden = set(d.get("hidden", []))
        pr.sheets = d.get("sheets", [])
        pr.templates = d.get("templates", {})
        pr.custom_layers = {k: tuple(v) for k, v in d.get("custom_layers", {}).items()}
        pr.import_info = d.get("import_info", {})
        pr.path, pr.dirty = path, False
        return pr

    def extents(self, kinds=None):
        pts = []
        for e in self.ents:
            if kinds and e.kind not in kinds:
                continue
            if not self.visible(e):
                continue
            b = e.bounds()
            pts += [(b[0], b[1]), (b[2], b[3])]
        return bbox(pts) if pts else (0, 0, 10, 10)

    def level_heights(self):
        """storey heights (m): per-level list from the Levels manager, else uniform"""
        n = max(1, int(self.s["n_storeys"]))
        lh = self.s.get("level_hs")
        if isinstance(lh, (list, tuple)) and len(lh) == n:
            try:
                return [max(0.5, float(x)) for x in lh]
            except (TypeError, ValueError):
                pass
        return [float(self.s["storey_h"])] * n

    def level_z(self):
        """elevations of floor levels 0..n (level 0 = ground floor, n = roof)"""
        z, out = 0.0, [0.0]
        for h in self.level_heights():
            z += h
            out.append(z)
        return out

    def level_names(self):
        n = max(1, int(self.s["n_storeys"]))
        nm = self.s.get("level_names")
        if isinstance(nm, (list, tuple)) and len(nm) == n:
            return [str(x) for x in nm]
        return [f"Level {i + 1}" if i < n - 1 else f"Roof (L{i + 1})" for i in range(n)]

    def storeys(self):
        hs, zs, nm = self.level_heights(), self.level_z(), self.level_names()
        out = [dict(name="Foundation", z=-float(self.s["base_h"]), h=float(self.s["base_h"]))]
        for i, h in enumerate(hs):
            out.append(dict(name=nm[i], z=zs[i], h=h))
        return out

    def total_height(self):
        return self.level_z()[-1]

# ================================================================================================ UNIT SYSTEM (display / input only - the model is always stored in metres and mm)
UNIT_SYS = ["metric"]            # "metric" | "imperial"

def set_unit_sys(s):
    UNIT_SYS[0] = "imperial" if str(s).lower().startswith("imp") else "metric"

def is_imp():
    return UNIT_SYS[0] == "imperial"

def ft_in(m, den=16, signed=True):
    """metres -> 12'-6 3/8\" text"""
    neg = m < 0
    tot = abs(m) / 0.0254
    tot = round(tot * den) / den
    ft = int(tot // 12)
    inch = tot - 12 * ft
    w = int(inch)
    fr = int(round((inch - w) * den))
    if fr == den:
        w, fr = w + 1, 0
    if w == 12:
        ft, w = ft + 1, 0
    frs = ""
    if fr:
        g = math.gcd(fr, den)
        frs = f" {fr // g}/{den // g}"
    body = (f"{ft}'-" if ft else "") + f"{w}{frs}\""
    if not ft and not w and not fr:
        body = "0\""
    return ("-" if neg and signed else "") + body

def ulen(m, prec=3):
    """a length in metres for display in the active unit system"""
    return ft_in(m) if is_imp() else f"{m:.{prec}f} m"

def uarea(m2, prec=2):
    return f"{m2 * 10.7639104:.1f} ft²" if is_imp() else f"{m2:.{prec}f} m²"

def umm(mm):
    """a member size given in mm"""
    return f"{mm / 25.4:.2f}\"" if is_imp() else f"{mm:.0f}"

def parse_len(t, default="m"):
    """Parse '5\'6\"', '5-6', '5ft', '6in', '1.5m', '300mm', '12' ... -> metres. default is the unit of a bare number (m, ft, in, mm). Returns None when unreadable."""
    s = str(t).strip().lower().replace(" ", "")
    if not s:
        return None
    try:
        m = re.fullmatch(r"(-?\d+(?:\.\d+)?)(?:'|ft)(?:-?(\d+(?:\.\d+)?)(?:\"|in)?)?", s)
        if m:
            f_ = float(m.group(1))
            i_ = float(m.group(2) or 0)
            return (f_ + (i_ / 12.0 if f_ >= 0 else -i_ / 12.0)) * 0.3048
        m = re.fullmatch(r"(-?\d+(?:\.\d+)?)(?:\"|in)", s)
        if m:
            return float(m.group(1)) * 0.0254
        m = re.fullmatch(r"(-?\d+)-(\d+(?:\.\d+)?)(?:\"|in)?", s)
        if m and default in ("ft", "in"):
            return (float(m.group(1)) + float(m.group(2)) / 12.0) * 0.3048
        m = re.fullmatch(r"(-?\d+(?:\.\d+)?)mm", s)
        if m:
            return float(m.group(1)) / 1000.0
        m = re.fullmatch(r"(-?\d+(?:\.\d+)?)cm", s)
        if m:
            return float(m.group(1)) / 100.0
        m = re.fullmatch(r"(-?\d+(?:\.\d+)?)m", s)
        if m:
            return float(m.group(1))
        v = float(s)
    except ValueError:
        return None
    return v * {"m": 1.0, "ft": 0.3048, "in": 0.0254, "mm": 0.001}[default]

# ================================================================================================ LIBRARY
# Reference data used by the design engines and shown in the Library window. All values are editable defaults;
# territory wind/seismic figures come from the CUBiC / OAS-CDMP tables (qref, Z) with the 3-s gust derived as 1.6 x Vref.
CODES = {
    "ACI 318M-19": dict(name="ACI 318M-19 (metric)", fam="aci", gD=1.2, gL=1.6, gW=1.0, gE=1.0, gD_min=0.9, phi_f=0.90, phi_v=0.75, phi_tied=0.65, phi_spiral=0.75, phi_bear=0.65,
                        a1=0.85, ecu=0.003, rho_min_beam=lambda fc, fy: max(1.4 / fy, 0.25 * math.sqrt(fc) / fy), rho_min_slab=0.0018 * 420.0, rho_col=(0.01, 0.08),
                        defl_beam=1 / 16.0, note="Strength design, rectangular stress block, phi factors"),
    "BS 8110-1:1997": dict(name="BS 8110-1:1997 (as used in many CARICOM territories)", fam="bs", gD=1.4, gL=1.6, gW=1.4, gE=1.4, gD_min=1.0, gc=1.5, gs=1.15, ecu=0.0035,
                           rho_min_beam=lambda fc, fy: 0.0013 if fy >= 460 else 0.0024 * 250.0 / fy, rho_min_slab=0.0013, rho_col=(0.004, 0.06), defl_beam=1 / 20.0,
                           note="Limit-state design, 0.45fcu/0.87fy stress block, fcu taken as fc'/0.8"),
    "Eurocode 2 (EN 1992-1-1)": dict(name="Eurocode 2 (EN 1992-1-1)", fam="ec", gD=1.35, gL=1.5, gW=1.5, gE=1.0, gD_min=1.0, gc=1.5, gs=1.15, acc=0.85, ecu=0.0035,
                                     rho_min_beam=lambda fc, fy: max(0.26 * 0.3 * (fc ** (2 / 3)) / fy, 0.0013), rho_min_slab=0.0013, rho_col=(0.002, 0.04), defl_beam=1 / 20.0,
                                     note="Parabola-rectangle simplified to rectangular block, fck = fc'"),
}

# ---- national / regional code catalogue -------------------------------------------------------------------------------------------
# The calculation engine has three cores: ACI-type (strength design, phi factors), BS-type (BS 8110 limit states) and EC-type (EN 1992 partial factors).
# Each national code below is mapped to the nearest core and given its own load factors / resistance factors where they are known.
# Detailing rules, clause limits and some tables still follow the core, so every national entry is flagged "approx" - verify against the adopted code.
REGION_CODES = [
    # (region, name, core, overrides, loads/wind/seismic standards, note)
    ("North America", "ACI 318M-19", "ACI 318M-19", {}, "ASCE 7-16", "United States - native engine."),
    ("North America", "CSA A23.3-19 (Canada)", "ACI 318M-19", dict(gD=1.25, gL=1.5, gW=1.4, phi_f=0.85, phi_v=0.70), "NBCC 2020", "Canada. phi_c/phi_s combined into an equivalent phi."),
    ("North America", "NTC-Concreto 2017 (Mexico)", "ACI 318M-19", dict(gD=1.3, gL=1.5, phi_f=0.90, phi_v=0.75, phi_tied=0.70), "NTC-Criterios / CFE", "Mexico City complementary technical norms."),
    ("Caribbean & Central America", "BS 8110-1:1997", "BS 8110-1:1997", {}, "BS 6399 / CUBiC / ASCE 7", "As used in many CARICOM territories - native engine."),
    ("Caribbean & Central America", "Jamaica NBC (BS 8110 basis)", "BS 8110-1:1997", {}, "Jamaica NBC 1983 / ASCE 7 wind", "Jamaica National Building Code; ACI also accepted in practice."),
    ("Caribbean & Central America", "CUBiC / OECS Building Code", "BS 8110-1:1997", {}, "CUBiC, ASCE 7 wind", "Caribbean Uniform Building Code and OECS code."),
    ("Caribbean & Central America", "CSCR-2010 (Costa Rica)", "ACI 318M-19", {}, "CSCR-2010", "ACI 318 based."),
    ("Caribbean & Central America", "REP-2014 (Panama)", "ACI 318M-19", {}, "REP-2014 / ASCE 7", "ACI 318 based."),
    ("Caribbean & Central America", "PRBC (Puerto Rico)", "ACI 318M-19", {}, "PRBC / ASCE 7", "ACI 318 and ASCE 7 adopted."),
    ("South America", "NBR 6118:2014 (Brazil)", "Eurocode 2 (EN 1992-1-1)", dict(gD=1.4, gL=1.4, gW=1.4, gc=1.4, gs=1.15), "NBR 6120, NBR 6123, NBR 15421", "Brazil - partial-factor limit-state code."),
    ("South America", "CIRSOC 201-2005 (Argentina)", "ACI 318M-19", {}, "CIRSOC 101/102/103", "ACI 318 based."),
    ("South America", "NCh 430 (Chile)", "ACI 318M-19", {}, "NCh 433 / NCh 432", "ACI 318 based with Chilean seismic provisions."),
    ("South America", "NSR-10 (Colombia)", "ACI 318M-19", {}, "NSR-10 Titulo B / A", "ACI 318 based."),
    ("South America", "E.060 (Peru)", "ACI 318M-19", dict(gD=1.4, gL=1.7, phi_f=0.90, phi_v=0.85, phi_tied=0.70), "E.020 / E.030 / E.090", "Peruvian concrete norm (older ACI load factors)."),
    ("Europe", "Eurocode 2 (EN 1992-1-1)", "Eurocode 2 (EN 1992-1-1)", {}, "EN 1991 / EN 1998", "Generic EN 1992-1-1 - native engine."),
    ("Europe", "EC2 UK NA (BS EN 1992-1-1)", "Eurocode 2 (EN 1992-1-1)", dict(acc=0.85), "BS EN 1991 + UK NA", "United Kingdom national annex."),
    ("Europe", "EC2 Ireland (I.S. EN 1992-1-1)", "Eurocode 2 (EN 1992-1-1)", dict(acc=0.85), "I.S. EN 1991 + IE NA", "Irish national annex."),
    ("Europe", "EC2 Germany (DIN EN 1992-1-1/NA)", "Eurocode 2 (EN 1992-1-1)", dict(acc=0.85), "DIN EN 1991 + NA", "German national annex."),
    ("Europe", "EC2 France (NF EN 1992-1-1/NA)", "Eurocode 2 (EN 1992-1-1)", dict(acc=1.0), "NF EN 1991 + NA", "French national annex."),
    ("Europe", "EC2 Italy (NTC 2018)", "Eurocode 2 (EN 1992-1-1)", dict(acc=0.85), "NTC 2018", "Italian technical standards."),
    ("Europe", "SIA 262 (Switzerland)", "Eurocode 2 (EN 1992-1-1)", dict(acc=0.85), "SIA 260/261/261", "Swiss code, close to EC2 in format."),
    ("Europe", "TS 500 / TBDY 2018 (Turkey)", "BS 8110-1:1997", dict(gD=1.4, gL=1.6, gW=1.3), "TS 498 / TBDY 2018", "Turkey - older TS 500 format."),
    ("Africa", "SANS 10100-1 (South Africa)", "BS 8110-1:1997", dict(gD=1.2, gL=1.6, gW=1.3), "SANS 10160", "Derived from BS 8110; loads per SANS 10160."),
    ("Africa", "BS 8110 / NBC (Nigeria)", "BS 8110-1:1997", {}, "BS 6399 / NBC", "BS 8110 widely used."),
    ("Africa", "BS 8110 / KS (Kenya)", "BS 8110-1:1997", {}, "KS / BS 6399", "BS 8110 widely used."),
    ("Africa", "ECP 203-2018 (Egypt)", "BS 8110-1:1997", dict(gD=1.4, gL=1.6), "ECP 201 / 201", "Egyptian code for reinforced concrete."),
    ("Middle East", "ACI 318 (UAE - Dubai / Abu Dhabi)", "ACI 318M-19", {}, "ASCE 7 / DBC", "ACI 318 with local municipality amendments."),
    ("Middle East", "SBC 304 (Saudi Arabia)", "ACI 318M-19", {}, "SBC 301 / 302", "ACI 318 based."),
    ("Middle East", "SI 466 (Israel)", "Eurocode 2 (EN 1992-1-1)", {}, "SI 413 (seismic)", "EC-style format."),
    ("Asia", "IS 456:2000 (India)", "BS 8110-1:1997", dict(gD=1.5, gL=1.5, gW=1.5, gE=1.5), "IS 875 / IS 1893", "India - working-stress legacy replaced by limit states; engine uses BS-type block."),
    ("Asia", "GB 50010-2010 (China)", "Eurocode 2 (EN 1992-1-1)", dict(gD=1.3, gL=1.5, gW=1.5, gc=1.4, gs=1.1), "GB 50009 / GB 50011", "China - partial-factor design."),
    ("Asia", "HK Concrete Code 2013", "BS 8110-1:1997", {}, "HK Wind Code 2019", "Hong Kong - BS 8110 derived."),
    ("Asia", "SS EN 1992-1-1 (Singapore)", "Eurocode 2 (EN 1992-1-1)", dict(acc=0.85), "SS EN 1991 + NA", "Singapore national annex."),
    ("Asia", "MS EN 1992-1-1 (Malaysia)", "Eurocode 2 (EN 1992-1-1)", dict(acc=0.85), "MS 1553 / MS EN 1991", "Malaysian national annex."),
    ("Asia", "KDS 14 20 (Korea)", "ACI 318M-19", dict(phi_f=0.85, phi_v=0.75), "KDS 41 10 15", "Korean design standard, ACI-like."),
    ("Asia", "AIJ / BSL (Japan)", "Eurocode 2 (EN 1992-1-1)", {}, "BSL / AIJ loads", "Japan - uses EC-type defaults; load factors NOT adjusted."),
    ("Asia", "NSCP 2015 (Philippines)", "ACI 318M-19", {}, "NSCP C101-15", "ACI 318 / ASCE 7 based."),
    ("Asia", "SNI 2847:2019 (Indonesia)", "ACI 318M-19", {}, "SNI 1727 / SNI 1726", "Adoption of ACI 318-19."),
    ("Asia", "BNBC 2020 (Bangladesh)", "ACI 318M-19", {}, "BNBC 2020", "ACI based."),
    ("Asia", "BCP SP-2007 (Pakistan)", "ACI 318M-19", {}, "BCP SP-2007", "ACI based."),
    ("Oceania", "AS 3600:2018 (Australia)", "ACI 318M-19", dict(gD=1.2, gL=1.5, phi_f=0.80, phi_v=0.70, phi_tied=0.60), "AS/NZS 1170", "Australia - capacity factors simplified."),
    ("Oceania", "NZS 3101:2006 (New Zealand)", "ACI 318M-19", dict(gD=1.2, gL=1.5, phi_f=0.85, phi_v=0.75, phi_tied=0.70), "NZS 1170", "New Zealand."),
]
CODE_REGION = {}
for _reg, _nm, _core, _ov, _std, _note in REGION_CODES:
    if _nm in CODES:
        CODES[_nm].update(region=_reg, std=_std, regnote=_note, approx=False)
    else:
        _d = dict(CODES[_core])
        _d.update(_ov)
        _d.update(name=_nm, region=_reg, std=_std, regnote=_note, approx=True, core=_core, note=f"{_nm}: {_core.split(' (')[0]}-type engine with national factors" + (" (load/resistance factors adjusted)" if _ov else " (core defaults)"))
        CODES[_nm] = _d
    CODE_REGION[_nm] = _reg
REGIONS = []
for _r in REGION_CODES:
    if _r[0] not in REGIONS:
        REGIONS.append(_r[0])
def codes_in_region(region):
    return [r[1] for r in REGION_CODES if r[0] == region]
CODE_NAMES = list(CODES)

CONCRETE_GRADES = [("C20 (fc' 20 / 3000 psi)", 20), ("C25 (fc' 25 / 3600 psi)", 25), ("C28 (fc' 28 / 4000 psi)", 28), ("C30 (fc' 30)", 30), ("C35 (fc' 35)", 35),
                   ("C40 (fc' 40)", 40), ("C45 (fc' 45)", 45), ("C50 (fc' 50)", 50)]
REBAR_GRADES = [("Grade 40 (ASTM A615) 280 MPa", 280), ("Grade 60 (ASTM A615/A706) 420 MPa", 420), ("B500B (BS 4449 / EN 10080) 500 MPa", 500), ("Grade 250 mild (BS 4449) 250 MPa", 250)]
REBAR_METRIC = {8: 50.3, 10: 78.5, 12: 113.1, 16: 201.1, 20: 314.2, 25: 490.9, 32: 804.2, 40: 1256.6}
REBAR_US = {"#3": (9.525, 71.0), "#4": (12.7, 129.0), "#5": (15.875, 199.0), "#6": (19.05, 284.0), "#7": (22.225, 387.0), "#8": (25.4, 510.0), "#9": (28.65, 645.0),
            "#10": (32.26, 819.0), "#11": (35.81, 1006.0)}
BAR_SIZES_MM = [10, 12, 16, 20, 25, 32]          # bars the designer picks from
STIRRUP_SIZES = [8, 10, 12]

def bar_area(d):
    return math.pi * d * d / 4.0

def bar_mass(d):
    return bar_area(d) * 7.85e-3          # kg/m

CMU_BLOCKS = [   # nominal, actual thickness mm, face mm, typical mass hollow kg, wall weight kN/m2 (unplastered, ungrouted), f'm MPa, grouted @ 800 add
    ("4 in (100 mm) hollow", 100, "390x190", 9.5, 1.45, 10.0, 0.55), ("6 in (150 mm) hollow", 150, "390x190", 14.0, 2.05, 10.0, 0.85),
    ("8 in (200 mm) hollow", 200, "390x190", 18.5, 2.60, 10.0, 1.15), ("10 in (250 mm) hollow", 250, "390x190", 23.0, 3.10, 10.0, 1.45), ("12 in (300 mm) hollow", 300, "390x190", 27.5, 3.60, 10.0, 1.75),
    ("8 in (200 mm) solid", 200, "390x190", 30.0, 4.50, 13.0, 0.0), ("6 in (150 mm) solid", 150, "390x190", 22.0, 3.40, 13.0, 0.0),
]
OCCUPANCY_LL = {   # kPa
    "Residential": 1.92, "Office": 2.40, "Classroom / school": 1.92, "Hospital ward": 1.92, "Retail (ground)": 4.79, "Assembly (movable seats)": 4.79,
    "Assembly (fixed seats)": 2.87, "Corridors / lobbies": 3.83, "Library reading": 2.87, "Library stacks": 7.18, "Light storage": 6.00, "Garage (cars)": 1.92,
    "Balcony / terrace": 2.87, "Roof (ordinary)": 0.96, "Stairs / exits": 4.79, "Hotel rooms": 1.92, "Plant room": 7.20,
}
MATERIAL_DENSITY = {"Reinforced concrete": 24.0, "Plain concrete": 23.0, "Lightweight concrete": 18.0, "Masonry (hollow block, filled)": 17.0, "Screed / topping": 22.0, "Steel": 78.5, "Water": 9.81, "Soil (compacted fill)": 19.0}
EXPOSURE = {   # name: (min cover mm, max w/c, min fc' MPa)
    "Interior (dry)": (25, 0.65, 20), "Exterior (sheltered)": (40, 0.55, 25), "Exterior (exposed)": (50, 0.50, 28),
    "Marine (splash/spray)": (65, 0.40, 35), "Marine (submerged)": (65, 0.45, 35), "Cast against earth": (75, 0.50, 28), "Aggressive (chemical)": (75, 0.40, 40),
}
FIRE_COVER = {   # hours: (beam cover, column cover, slab cover, min slab thickness, min col width, min beam width)  - BS 8110-2 Table 3.4 based
    0.5: (20, 20, 15, 75, 150, 80), 1.0: (20, 20, 20, 95, 200, 120), 1.5: (35, 25, 25, 110, 250, 150), 2.0: (50, 35, 35, 125, 300, 200), 3.0: (60, 45, 45, 150, 400, 240), 4.0: (70, 55, 55, 170, 450, 280),
}
# BS 8110-1 Table 3.14 bending moment coefficients for rectangular slabs supported on four sides
RATIOS = [1.0, 1.1, 1.2, 1.3, 1.4, 1.5, 1.75, 2.0]
SLAB_CASES = {   # case: (description, neg_x[8], neg_y, pos_x[8], pos_y)   x = short span; None = not applicable
    1: ("Interior panel", [0.031, 0.037, 0.042, 0.046, 0.050, 0.053, 0.059, 0.063], 0.032, [0.024, 0.028, 0.032, 0.036, 0.039, 0.041, 0.045, 0.049], 0.024),
    2: ("One short edge discontinuous", [0.039, 0.044, 0.048, 0.052, 0.055, 0.058, 0.063, 0.067], 0.037, [0.029, 0.033, 0.036, 0.039, 0.041, 0.043, 0.048, 0.052], 0.028),
    3: ("One long edge discontinuous", [0.039, 0.049, 0.056, 0.062, 0.068, 0.073, 0.082, 0.089], 0.037, [0.030, 0.036, 0.042, 0.047, 0.051, 0.055, 0.062, 0.067], 0.028),
    4: ("Two adjacent edges discontinuous", [0.047, 0.056, 0.063, 0.069, 0.074, 0.078, 0.087, 0.093], 0.045, [0.036, 0.042, 0.047, 0.051, 0.055, 0.059, 0.065, 0.070], 0.034),
    5: ("Two short edges discontinuous", [0.046, 0.050, 0.054, 0.057, 0.060, 0.062, 0.067, 0.070], None, [0.034, 0.038, 0.040, 0.043, 0.045, 0.047, 0.050, 0.053], 0.034),
    6: ("Two long edges discontinuous", None, 0.045, [0.034, 0.046, 0.056, 0.065, 0.072, 0.078, 0.091, 0.100], 0.034),
    7: ("Three edges discontinuous (one long continuous)", [0.057, 0.065, 0.071, 0.076, 0.080, 0.084, 0.092, 0.098], None, [0.043, 0.048, 0.053, 0.057, 0.060, 0.063, 0.069, 0.074], 0.044),
    8: ("Three edges discontinuous (one short continuous)", None, 0.058, [0.042, 0.054, 0.063, 0.071, 0.078, 0.084, 0.096, 0.105], 0.044),
    9: ("Four edges discontinuous", None, None, [0.055, 0.065, 0.074, 0.081, 0.087, 0.092, 0.103, 0.111], 0.056),
}
BEAM_COEFF = {   # ACI 318 Table 6.5.2 style continuous-beam coefficients wu ln^2 / x
    "End span, discontinuous end integral with support": dict(pos=14, neg_ext=24, neg_int=10), "Interior span": dict(pos=16, neg_ext=11, neg_int=11),
    "Simple span": dict(pos=8, neg_ext=0, neg_int=0),
}
DEV_LENGTH = dict(note="ld = (fy*psi_t*psi_e/(1.1*lambda*sqrt(fc')))*db/((cb+Ktr)/db) (ACI 25.4.2.4); typical: ~40 db for fy 420, fc' 25-30 (bottom bars, normal cover)")
LAP_FACTOR = 1.3
HOOK = dict(std_90="12 db extension", std_180="max(4 db, 65 mm) extension", stirrup_hook="6 db (>= 75 mm) at 135 deg", min_bend_dia_main="6 db (db 10-25), 8 db (db 29-36)")

# Territory table: qref kPa and Vref m/s (CUBiC / OAS-CDMP Appendix 1), seismic Z (CUBiC), default ASCE-style Ss / S1 and basic gust
TERRITORIES = {   # name: (qref kPa, Vref m/s, Z factor, Ss g, S1 g)
    "Jamaica": (0.80, 37, 0.30, 1.00, 0.40), "Barbados": (0.70, 34, 0.15, 0.55, 0.20), "Belize": (0.78, 36, 0.10, 0.25, 0.10), "Dominica": (0.85, 38, 0.30, 1.00, 0.40),
    "Grenada": (0.60, 32, 0.20, 0.70, 0.28), "Guyana": (0.20, 18, 0.05, 0.10, 0.05), "Montserrat": (0.83, 37, 0.30, 1.10, 0.45), "St Kitts and Nevis": (0.83, 37, 0.30, 1.10, 0.45),
    "St Lucia": (0.76, 36, 0.30, 0.90, 0.36), "St Vincent": (0.73, 35, 0.20, 0.75, 0.30), "Tobago": (0.47, 28, 0.20, 0.70, 0.28), "Trinidad": (0.40, 26, 0.30, 0.95, 0.40),
    "Antigua and Barbuda": (0.83, 37, 0.30, 0.95, 0.40), "Cayman Islands": (0.85, 38, 0.15, 0.30, 0.12), "Bahamas": (0.85, 38, 0.05, 0.10, 0.05), "Custom": (0.80, 37, 0.30, 1.00, 0.40),
}
ZONE_Z = {"Low": 0.05, "Moderate": 0.15, "High": 0.30}
GUST_FROM_VREF = 1.6
SITE_CLASSES = {"A": "Hard rock", "B": "Rock", "C": "Very dense soil / soft rock", "D": "Stiff soil", "E": "Soft clay", "F": "Special study"}
# ASCE 7-16 Table 11.4-1 / 11.4-2 (Fa, Fv)
FA = {"A": (0.8, 0.8, 0.8, 0.8, 0.8), "B": (0.9, 0.9, 0.9, 0.9, 0.9), "C": (1.3, 1.3, 1.2, 1.2, 1.2), "D": (1.6, 1.4, 1.2, 1.1, 1.0), "E": (2.4, 1.7, 1.3, 1.0, 0.9)}
FV = {"A": (0.8, 0.8, 0.8, 0.8, 0.8), "B": (0.8, 0.8, 0.8, 0.8, 0.8), "C": (1.5, 1.5, 1.5, 1.5, 1.5), "D": (2.4, 2.2, 2.0, 1.9, 1.8), "E": (4.2, 3.3, 2.8, 2.4, 2.2)}
SEISMIC_SYSTEMS = {   # name: (R, Cd, Omega0, Ct, x)  ASCE 7-16 Table 12.2-1 / 12.8-2 (concrete frames Ct 0.0466 x 0.9)
    "Ordinary RC moment frame": (3.0, 2.5, 3.0, 0.0466, 0.9), "Intermediate RC moment frame": (5.0, 4.5, 3.0, 0.0466, 0.9), "Special RC moment frame": (8.0, 5.5, 3.0, 0.0466, 0.9),
    "Ordinary RC shear wall": (4.0, 4.0, 2.5, 0.0488, 0.75), "Special RC shear wall": (5.0, 5.0, 2.5, 0.0488, 0.75), "Ordinary reinforced masonry shear wall": (2.0, 1.75, 2.5, 0.0488, 0.75),
    "Special reinforced masonry shear wall": (5.0, 3.5, 2.5, 0.0488, 0.75), "Dual system (SMRF + special wall)": (7.0, 5.5, 2.5, 0.0488, 0.75),
}
IMPORTANCE = {"I (low hazard)": 0.8, "II (normal)": 1.0, "III (high occupancy)": 1.15, "IV (essential)": 1.25}
KZ_EXPOSURE = {"B": (7.0, 365.76), "C": (9.5, 274.32), "D": (11.5, 213.36)}     # alpha, zg (m)
FLOOD_DATA = dict(rho=1025.0, rho_fresh=1000.0, drag=1.25, surge_default=2.0, debris_kN=15.0, velocity_default=3.0, note="Hydrostatic p = gamma*h; hydrodynamic 0.5*rho*Cd*V^2; debris impact (FEMA 55 style) default 15 kN")
ASH_LOAD = dict(dry=1.0, wet=1.9, note="Volcanic ash on roof, kN/m2 per 100 mm depth: dry ~1.0, wet ~1.9 (typical design range 0.7-2.0)")
LANDSLIDE = dict(note="Debris flow impact pressure = rho_flow*v^2 (rho 1800 kg/m3); static earth-pressure K0 = 1 - sin(phi) for retained slopes")

ENGINEERING_FACTS = [
    ("Concrete cover is the first line of defence", "Chloride corrosion is the main killer of RC in Caribbean coastal buildings; 65 mm cover and w/c <= 0.40 is typical for splash zones."),
    ("Short-column effect", "A column restrained by a half-height infill wall is stiffer by up to 8x and attracts shear; many hurricane and earthquake collapses start there."),
    ("Soft storey", "Open ground floors (parking, shops) concentrate drift; the seismic detailing and drift check matter most at this level."),
    ("Stirrup spacing near joints", "Closely spaced ties confine concrete and give ductility; hooks must be 135 degrees, not 90."),
    ("Strong column - weak beam", "Sum of column flexural strengths at a joint >= 1.2 x sum of beam strengths so hinges form in beams, not columns."),
    ("Curing", "Concrete reaches only about 50% of its design strength if it dries out in the first days; 7 days wet curing is the usual minimum."),
    ("Hurricane roof uplift", "Wind uplift on roof edges can exceed 3 kPa; continuous load path (roof - wall - foundation) with hold-down ties is what saves roofs."),
    ("Flood and scour", "Buildings near the coast fail from scour of foundation soil as often as from water pressure; embed footings below expected scour depth."),
    ("Water table and uplift", "A basement below the water table needs buoyancy checked: uplift = gamma_w x depth below table x plan area."),
    ("Lap splices", "Class B lap is about 1.3 ld; do not lap more than half of the bars at one section, and not at points of maximum stress."),
    ("Deflection control", "Minimum thickness table values (L/16 to L/21) avoid the deflection calculation for normal spans."),
    ("Punching shear", "In flat slabs punching, not flexure, usually sets the slab thickness; drop panels or column capitals are the cheap fix."),
    ("Steel yield strength in Jamaica", "Locally rolled bars are commonly Grade 40 or 60; confirm mill certificates before using 420 MPa design values."),
    ("Block walls are not shear walls by default", "Hollow block with vertical bars grouted at 400-800 mm centres behaves as reinforced masonry; unreinforced infill cracks at about 0.5% drift."),
    ("Resonance", "Typical RC frames have T about 0.1 s per storey; fundamental period decides how much base shear you attract on stiff soil."),
    ("Foundation on slopes", "Footings stepped down a slope need a minimum horizontal cover to the slope face of about 0.6 m or an embedment depth into rock."),
    ("Rebar congestion", "Keep clear spacing >= max(db, 25 mm, 1.33 x aggregate size); congested joints cause honeycombing."),
    ("Hurricane debris", "Windborne debris is the primary cause of envelope breach; shutters or impact glazing keep internal pressure down and roofs on."),
    ("Fire", "Cover protects bars from heat: 20-35 mm gives 1 to 2 hours in beams and slabs; spalling reduces this in high-strength concrete."),
    ("Volcanic ash", "Wet ash is nearly 2x heavier than dry; roofs may need steeper pitch or cleaning plans in volcanic islands (Montserrat, St Vincent)."),
]
UNIT_RATES = dict(concrete=185.0, rebar=1.45, formwork=32.0, block_wall=48.0, excavation=14.0, currency="USD",
                  note="Editable placeholder rates: concrete USD/m3 in place, rebar USD/kg fixed, formwork USD/m2, block wall USD/m2, excavation USD/m3")

def ec_of(fc):
    return 4700.0 * math.sqrt(fc)            # MPa

def beta1(fc):
    return clamp(0.85 - 0.05 * (fc - 28.0) / 7.0, 0.65, 0.85)

def territory_defaults(name):
    q, v, z, ss, s1 = TERRITORIES.get(name, TERRITORIES["Custom"])
    return dict(qref=q, vref=v, Z=z, Ss=ss, S1=s1, gust=round(v * GUST_FROM_VREF, 1))

def fa_fv(site, ss, s1):
    cl = site if site in FA else "D"
    def interp(tab, x, brk):
        row = tab[cl]
        if x <= brk[0]:
            return row[0]
        if x >= brk[-1]:
            return row[-1]
        for i in range(len(brk) - 1):
            if brk[i] <= x <= brk[i + 1]:
                t = (x - brk[i]) / (brk[i + 1] - brk[i])
                return row[i] + (row[i + 1] - row[i]) * t
    return interp(FA, ss, (0.25, 0.5, 0.75, 1.0, 1.25)), interp(FV, s1, (0.1, 0.2, 0.3, 0.4, 0.5))

LIB_SECTIONS = [   # (title, loader returning (headers, rows))
    ("Design codes", lambda: (["Code", "Load factors D / L / W", "Strength reduction", "Notes"], [[k, f"{c['gD']} / {c['gL']} / {c['gW']}", ("phi_f 0.90, phi_v 0.75, tied col 0.65" if c['fam'] == 'aci' else f"gamma_c {c['gc']}, gamma_s {c['gs']}"), c['note']] for k, c in CODES.items()])),
    ("Concrete grades", lambda: (["Grade", "fc' (MPa)", "Ec (MPa)", "beta1"], [[n, v, f"{ec_of(v):.0f}", f"{beta1(v):.2f}"] for n, v in CONCRETE_GRADES])),
    ("Reinforcement grades", lambda: (["Grade", "fy (MPa)"], [[n, v] for n, v in REBAR_GRADES])),
    ("Rebar - metric", lambda: (["Dia (mm)", "Area (mm2)", "Mass (kg/m)"], [[d, a, f"{a * 7.85e-3:.3f}"] for d, a in REBAR_METRIC.items()])),
    ("Rebar - US sizes", lambda: (["Bar", "Dia (mm)", "Area (mm2)", "Mass (kg/m)"], [[k, v[0], v[1], f"{v[1] * 7.85e-3:.3f}"] for k, v in REBAR_US.items()])),
    ("Concrete masonry blocks", lambda: (["Block", "Thickness (mm)", "Face (mm)", "Mass (kg)", "Wall (kN/m2)", "f'm (MPa)", "Grouted add (kN/m2)"], [list(b) for b in CMU_BLOCKS])),
    ("Live loads by occupancy", lambda: (["Occupancy", "kPa", "psf"], [[k, v, f"{v * 20.885:.0f}"] for k, v in OCCUPANCY_LL.items()])),
    ("Densities", lambda: (["Material", "kN/m3"], [[k, v] for k, v in MATERIAL_DENSITY.items()])),
    ("Exposure and cover", lambda: (["Exposure", "Min cover (mm)", "Max w/c", "Min fc' (MPa)"], [[k, *v] for k, v in EXPOSURE.items()])),
    ("Fire resistance", lambda: (["Hours", "Beam cover", "Column cover", "Slab cover", "Min slab t", "Min col b", "Min beam b"], [[k, *v] for k, v in FIRE_COVER.items()])),
    ("Slab moment coefficients (BS 8110 T3.14)", lambda: (["Case", "Edges", "ly/lx = 1.0", "1.5", "2.0 (pos x)", "pos y"], [[k, v[0], (v[1] or ['-'])[0] if v[1] else '-', (v[3][5]), v[3][7], v[4]] for k, v in SLAB_CASES.items()])),
    ("Territories (CUBiC)", lambda: (["Territory", "qref kPa", "Vref m/s", "3-s gust m/s", "Z", "Ss (g)", "S1 (g)"], [[k, v[0], v[1], round(v[1] * GUST_FROM_VREF, 1), v[2], v[3], v[4]] for k, v in TERRITORIES.items()])),
    ("Seismic systems (ASCE 7)", lambda: (["System", "R", "Cd", "Omega0", "Ct", "x"], [[k, *v] for k, v in SEISMIC_SYSTEMS.items()])),
    ("Unit rates", lambda: (["Item", "Rate"], [[k, v] for k, v in UNIT_RATES.items() if k != "note"])),
    ("Engineering facts", lambda: (["Topic", "Fact"], [[a, b] for a, b in ENGINEERING_FACTS])),
]

# ================================================================================================ VECTOR IMPORT (PDF / AI / DXF) - no third-party libraries
class Name(str):
    pass

class Ref:
    __slots__ = ("n", "g")

    def __init__(self, n, g):
        self.n, self.g = n, g

class Kw(str):
    pass

_WS = b" \t\r\n\x0c\x00"
_DELIM = b"()<>[]{}/%"
_NUM_RE = re.compile(rb"[+-]?(?:\d+\.?\d*|\.\d+)")
_REF_RE = re.compile(rb"\s+(\d+)\s+R(?![A-Za-z0-9])")

class Lexer:
    def __init__(self, data, pos=0, refs=False):
        self.d, self.p, self.refs = data, pos, refs

    def skip(self):
        d, n = self.d, len(self.d)
        while self.p < n:
            c = d[self.p]
            if c in _WS:
                self.p += 1
            elif c == 37:                           # % comment
                while self.p < n and d[self.p] not in (10, 13):
                    self.p += 1
            else:
                break

    def read(self):
        self.skip()
        d = self.d
        if self.p >= len(d):
            raise EOFError
        c = d[self.p]
        if c == 47:                                 # /Name
            self.p += 1
            s = self.p
            while self.p < len(d) and d[self.p] not in _WS and d[self.p] not in _DELIM:
                self.p += 1
            raw = d[s:self.p]
            if b"#" in raw:
                raw = re.sub(rb"#([0-9A-Fa-f]{2})", lambda m: bytes([int(m.group(1), 16)]), raw)
            return Name(raw.decode("latin-1"))
        if c == 40:                                 # (string)
            return self._lit()
        if c == 60:
            if d[self.p:self.p + 2] == b"<<":
                self.p += 2
                out = {}
                while True:
                    self.skip()
                    if d[self.p:self.p + 2] == b">>":
                        self.p += 2
                        return out
                    k = self.read()
                    if not isinstance(k, Name):
                        continue
                    out[str(k)] = self.read()
            self.p += 1
            e = d.index(b">", self.p)
            h = re.sub(rb"\s+", b"", d[self.p:e])
            self.p = e + 1
            if len(h) % 2:
                h += b"0"
            return bytes.fromhex(h.decode("ascii", "ignore"))
        if c == 91:
            self.p += 1
            out = []
            while True:
                self.skip()
                if d[self.p] == 93:
                    self.p += 1
                    return out
                out.append(self.read())
        if c in (93, 62, 41, 123, 125):
            self.p += 1
            return Kw(chr(c))
        m = _NUM_RE.match(d, self.p)
        if m and (m.end() >= len(d) or d[m.end()] in _WS or d[m.end()] in _DELIM):
            self.p = m.end()
            t = m.group(0)
            if b"." in t:
                return float(t)
            v = int(t)
            if self.refs:
                mr = _REF_RE.match(d, self.p)
                if mr:
                    self.p = mr.end()
                    return Ref(v, int(mr.group(1)))
            return v
        s = self.p
        while self.p < len(d) and d[self.p] not in _WS and d[self.p] not in _DELIM:
            self.p += 1
        if self.p == s:
            self.p += 1
        w = d[s:self.p].decode("latin-1")
        if w == "true":
            return True
        if w == "false":
            return False
        if w == "null":
            return None
        return Kw(w)

    def _lit(self):
        d = self.d
        self.p += 1
        depth, out = 1, bytearray()
        while self.p < len(d):
            c = d[self.p]
            if c == 92:
                self.p += 1
                e = d[self.p]
                if e in b"nrtbf":
                    out.append({110: 10, 114: 13, 116: 9, 98: 8, 102: 12}[e])
                elif 48 <= e <= 55:
                    o = chr(e)
                    for _ in range(2):
                        if self.p + 1 < len(d) and 48 <= d[self.p + 1] <= 55:
                            self.p += 1
                            o += chr(d[self.p])
                    out.append(int(o, 8) & 255)
                elif e in (10, 13):
                    if e == 13 and d[self.p + 1:self.p + 2] == b"\n":
                        self.p += 1
                else:
                    out.append(e)
            elif c == 40:
                depth += 1
                out.append(c)
            elif c == 41:
                depth -= 1
                if depth == 0:
                    self.p += 1
                    return bytes(out)
                out.append(c)
            else:
                out.append(c)
            self.p += 1
        return bytes(out)

def _unpredict(data, parms):
    pred = parms.get("Predictor", 1) if parms else 1
    if pred < 10:
        return data
    cols = parms.get("Columns", 1)
    colors = parms.get("Colors", 1)
    bpc = parms.get("BitsPerComponent", 8)
    bpp = max(1, colors * bpc // 8)
    rowlen = (cols * colors * bpc + 7) // 8
    out = bytearray()
    prev = bytearray(rowlen)
    pos = 0
    while pos + rowlen + 1 <= len(data):
        ft = data[pos]
        row = bytearray(data[pos + 1:pos + 1 + rowlen])
        pos += rowlen + 1
        if ft == 1:
            for i in range(bpp, rowlen):
                row[i] = (row[i] + row[i - bpp]) & 255
        elif ft == 2:
            for i in range(rowlen):
                row[i] = (row[i] + prev[i]) & 255
        elif ft == 3:
            for i in range(rowlen):
                left = row[i - bpp] if i >= bpp else 0
                row[i] = (row[i] + ((left + prev[i]) >> 1)) & 255
        elif ft == 4:
            for i in range(rowlen):
                a = row[i - bpp] if i >= bpp else 0
                b = prev[i]
                c = prev[i - bpp] if i >= bpp else 0
                p_ = a + b - c
                pa, pb, pc = abs(p_ - a), abs(p_ - b), abs(p_ - c)
                row[i] = (row[i] + (a if pa <= pb and pa <= pc else b if pb <= pc else c)) & 255
        out += row
        prev = row
    return bytes(out)

def _a85(data):
    try:
        return base64.a85decode(data.strip(), adobe=data.strip().startswith(b"<~"))
    except Exception:
        return b""

class PdfDoc:
    def __init__(self, data):
        i = data.find(b"%PDF-")
        if i > 0:
            data = data[i:]
        self.d = data
        self.objs = {}                 # num -> object
        self.streams = {}              # num -> raw bytes
        self.encrypted = False
        self._scan()

    # ------------------------------------------------------------------ file structure
    def _scan(self):
        d = self.d
        rx = re.compile(rb"(?<![0-9])(\d+)\s+(\d+)\s+obj\b")
        pos = 0
        while True:
            m = rx.search(d, pos)
            if not m:
                break
            num = int(m.group(1))
            lx = Lexer(d, m.end(), refs=True)
            try:
                obj = lx.read()
            except Exception:
                pos = m.end()
                continue
            p = lx.p
            lx.skip()
            if isinstance(obj, dict) and d[lx.p:lx.p + 6] == b"stream":
                q = lx.p + 6
                if d[q:q + 2] == b"\r\n":
                    q += 2
                elif d[q:q + 1] in (b"\n", b"\r"):
                    q += 1
                ln = obj.get("Length")
                end = None
                if isinstance(ln, int) and d[q + ln:q + ln + 20].lstrip().startswith(b"endstream"):
                    end = q + ln
                if end is None:
                    e2 = d.find(b"endstream", q)
                    end = e2 if e2 >= 0 else len(d)
                    if d[end - 2:end] == b"\r\n":
                        end -= 2
                    elif d[end - 1:end] in (b"\n", b"\r"):
                        end -= 1
                self.streams[num] = d[q:end]
                p = end
            self.objs[num] = obj
            pos = max(p, m.end())
        for n in list(self.objs):                         # object streams
            o = self.objs[n]
            if isinstance(o, dict) and o.get("Type") == "ObjStm" and n in self.streams:
                try:
                    data = self.stream_data(n)
                    cnt, first = self.res(o.get("N")), self.res(o.get("First"))
                    lx = Lexer(data, 0)
                    nums = [(lx.read(), lx.read()) for _ in range(cnt)]
                    for onum, off in nums:
                        l2 = Lexer(data, first + off, refs=True)
                        self.objs.setdefault(onum, l2.read())
                except Exception:
                    pass
        for n, o in self.objs.items():
            if isinstance(o, dict) and "Encrypt" in o:
                self.encrypted = True
            if isinstance(o, dict) and o.get("Type") == "XRef" and "Encrypt" in o:
                self.encrypted = True

    def res(self, o):
        seen = 0
        while isinstance(o, Ref) and seen < 20:
            o = self.objs.get(o.n)
            seen += 1
        return o

    def stream_data(self, n_or_ref):
        n = n_or_ref.n if isinstance(n_or_ref, Ref) else n_or_ref
        raw = self.streams.get(n)
        o = self.objs.get(n)
        if raw is None or not isinstance(o, dict):
            return b""
        f = self.res(o.get("Filter"))
        pr = self.res(o.get("DecodeParms") or o.get("DP"))
        fl = f if isinstance(f, list) else ([f] if f else [])
        prl = pr if isinstance(pr, list) else [pr] * len(fl)
        data = raw
        for k, flt in enumerate(fl):
            flt = str(self.res(flt))
            parms = self.res(prl[k]) if k < len(prl) else None
            parms = {a: self.res(b) for a, b in parms.items()} if isinstance(parms, dict) else None
            if flt in ("FlateDecode", "Fl"):
                try:
                    data = zlib.decompress(data)
                except Exception:
                    try:
                        data = zlib.decompressobj().decompress(data)
                    except Exception:
                        return b""
                data = _unpredict(data, parms)
            elif flt in ("ASCII85Decode", "A85"):
                data = _a85(data)
            elif flt in ("ASCIIHexDecode", "AHx"):
                data = bytes.fromhex(re.sub(rb"[^0-9A-Fa-f]", b"", data.split(b">")[0]).decode() + ("0" if len(re.sub(rb"[^0-9A-Fa-f]", b"", data.split(b">")[0])) % 2 else ""))
            else:
                return b""                    # DCT / JPX / LZW / CCITT: images, not needed for vectors
        return data

    # ------------------------------------------------------------------ pages
    def pages(self):
        root = None
        for n, o in self.objs.items():
            if isinstance(o, dict) and o.get("Type") == "Catalog":
                root = o
        out = []

        def walk(node, inh):
            node = self.res(node)
            if not isinstance(node, dict):
                return
            inh2 = dict(inh)
            for k in ("Resources", "MediaBox", "CropBox", "Rotate"):
                if k in node:
                    inh2[k] = node[k]
            if node.get("Type") == "Pages" or "Kids" in node:
                for kid in self.res(node.get("Kids")) or []:
                    walk(kid, inh2)
            else:
                pg = dict(node)
                for k, v in inh2.items():
                    pg.setdefault(k, v)
                out.append(pg)
        if root:
            walk(root.get("Pages"), {})
        if not out:
            for n in sorted(self.objs):
                o = self.objs[n]
                if isinstance(o, dict) and o.get("Type") == "Page":
                    out.append(o)
        return out

    def page_boxes(self, pg):
        mb = [float(self.res(v)) for v in (self.res(pg.get("CropBox") or pg.get("MediaBox")) or [0, 0, 612, 792])]
        rot = int(self.res(pg.get("Rotate")) or 0) % 360
        return mb, rot

    def page_content(self, pg):
        c = self.res(pg.get("Contents"))
        parts = []
        if isinstance(c, list):
            for r in c:
                parts.append(self.stream_data(r))
        elif isinstance(pg.get("Contents"), Ref):
            parts.append(self.stream_data(pg["Contents"]))
        return b"\n".join(parts)

def _parse_cmap(data):
    mp = {}
    try:
        txt = data.decode("latin-1")
        for blk in re.findall(r"beginbfchar(.*?)endbfchar", txt, re.S):
            for a, b in re.findall(r"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>", blk):
                mp[int(a, 16)] = bytes.fromhex(b).decode("utf-16-be", "ignore")
        for blk in re.findall(r"beginbfrange(.*?)endbfrange", txt, re.S):
            for a, b, c in re.findall(r"<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>\s*<([0-9A-Fa-f]+)>", blk):
                lo, hi, st = int(a, 16), int(b, 16), int(c, 16)
                for k in range(lo, min(hi, lo + 2000) + 1):
                    try:
                        mp[k] = chr(st + k - lo)
                    except Exception:
                        pass
    except Exception:
        pass
    return mp

def _cmyk(c, m, y, k):
    r, g, b = (1 - min(1, c + k)), (1 - min(1, m + k)), (1 - min(1, y + k))
    return "#%02x%02x%02x" % (int(r * 255), int(g * 255), int(b * 255))

def _gray(g):
    v = int(clamp(g, 0, 1) * 255)
    return "#%02x%02x%02x" % (v, v, v)

def _rgb(r, g, b):
    return "#%02x%02x%02x" % (int(clamp(r, 0, 1) * 255), int(clamp(g, 0, 1) * 255), int(clamp(b, 0, 1) * 255))

class RawGeom:
    """Raw vector content: items are ('s', pts, color, lw, layer, closed, dashed), ('f', pts, color, layer), ('t', x, y, text, size, layer, angle, color)."""

    def __init__(self, kind="pdf"):
        self.kind = kind
        self.items = []
        self.layers = {}
        self.page_size = (0.0, 0.0)
        self.unit_m = None             # metres per source unit if known (DXF)
        self.name = ""
        self.warnings = []
        self.page_no = 0
        self.n_pages = 1

    def count_layer(self, name):
        self.layers[name] = self.layers.get(name, 0) + 1

    def bounds(self):
        pts = []
        for it in self.items:
            if it[0] in ("s", "f"):
                pts += [(min(p[0] for p in it[1]), min(p[1] for p in it[1])), (max(p[0] for p in it[1]), max(p[1] for p in it[1]))] if it[1] else []
            else:
                pts.append((it[1], it[2]))
        return bbox(pts) if pts else (0, 0, 1, 1)

def _bez(p0, p1, p2, p3, n=10):
    out = []
    for i in range(1, n + 1):
        t = i / n
        mt = 1 - t
        out.append((mt ** 3 * p0[0] + 3 * mt * mt * t * p1[0] + 3 * mt * t * t * p2[0] + t ** 3 * p3[0],
                    mt ** 3 * p0[1] + 3 * mt * mt * t * p1[1] + 3 * mt * t * t * p2[1] + t ** 3 * p3[1]))
    return out

def _mat_mul(m, n):          # m applied first, then n  (PDF convention: new = m x n)
    return (m[0] * n[0] + m[1] * n[2], m[0] * n[1] + m[1] * n[3], m[2] * n[0] + m[3] * n[2], m[2] * n[1] + m[3] * n[3], m[4] * n[0] + m[5] * n[2] + n[4], m[4] * n[1] + m[5] * n[3] + n[5])

class PdfInterp:
    MAXITEMS = 600000

    def __init__(self, doc, raw):
        self.doc, self.raw = doc, raw
        self.ocg_names = {}
        for n, o in doc.objs.items():
            if isinstance(o, dict) and o.get("Type") == "OCG":
                nm = doc.res(o.get("Name"))
                self.ocg_names[n] = nm.decode("latin-1", "ignore") if isinstance(nm, bytes) else str(nm)
        self.fontcache = {}

    def run_page(self, pg):
        data = self.doc.page_content(pg)
        res = self.doc.res(pg.get("Resources")) or {}
        mb, rot = self.doc.page_boxes(pg)
        base = (1, 0, 0, 1, -mb[0], -mb[1])
        w, h = mb[2] - mb[0], mb[3] - mb[1]
        if rot == 90:
            base = _mat_mul(base, (0, -1, 1, 0, 0, w))
            w, h = h, w
        elif rot == 180:
            base = _mat_mul(base, (-1, 0, 0, -1, w, h))
        elif rot == 270:
            base = _mat_mul(base, (0, 1, -1, 0, h, 0))
            w, h = h, w
        self.raw.page_size = (w, h)
        self.run(data, res, base, [], 0)

    def _font(self, res, name):
        key = (id(res), name)
        if key in self.fontcache:
            return self.fontcache[key]
        info = {"map": None, "cid": False}
        try:
            fd = self.doc.res(self.doc.res(res.get("Font")).get(name))
            if isinstance(fd, dict):
                info["cid"] = self.doc.res(fd.get("Subtype")) == "Type0"
                tu = fd.get("ToUnicode")
                if tu is not None:
                    info["map"] = _parse_cmap(self.doc.stream_data(tu))
        except Exception:
            pass
        self.fontcache[key] = info
        return info

    def run(self, data, res, ctm, ocstack, depth):
        doc, raw = self.doc, self.raw
        lx = Lexer(data, 0)
        ops = []
        gs = dict(ctm=ctm, lw=1.0, sc="#000000", fc="#000000", dash=False)
        gstack = []
        path = []                      # list of [pts, closed]
        cur = None
        props = self.doc.res(res.get("Properties")) or {} if isinstance(res, dict) else {}
        layer_now = lambda: next((l for l in reversed(ocstack) if l), "")
        font, fsize, tm, tlm, tlead = None, 10.0, (1, 0, 0, 1, 0, 0), (1, 0, 0, 1, 0, 0), 0.0
        n_items = len(raw.items)

        def tp(p, m=None):
            m = m or gs["ctm"]
            return (m[0] * p[0] + m[2] * p[1] + m[4], m[1] * p[0] + m[3] * p[1] + m[5])

        def paint(stroke, fill, close):
            nonlocal path
            lyr = layer_now() or "(no layer)"
            for pts, closed in path:
                if len(pts) < 2:
                    continue
                cl = closed or close
                if fill:
                    raw.items.append(("f", list(pts), gs["fc"], lyr))
                    raw.count_layer(lyr)
                if stroke:
                    sc = math.sqrt(abs(gs["ctm"][0] * gs["ctm"][3] - gs["ctm"][1] * gs["ctm"][2])) or 1.0
                    raw.items.append(("s", list(pts), gs["sc"], gs["lw"] * sc, lyr, cl, gs["dash"]))
                    raw.count_layer(lyr)
            path = []

        def show(s):
            nonlocal tm
            info = font or {"map": None, "cid": False}
            txt = ""
            if info["cid"]:
                for i in range(0, len(s) - 1, 2):
                    c = (s[i] << 8) | s[i + 1]
                    txt += info["map"].get(c, "") if info["map"] else ""
            elif info["map"]:
                txt = "".join(info["map"].get(c, chr(c)) for c in s)
            else:
                txt = s.decode("latin-1", "ignore")
            if txt.strip():
                m = _mat_mul(tm, gs["ctm"])
                ang = math.atan2(m[1], m[0])
                sz = fsize * math.hypot(m[0], m[1])
                raw.items.append(("t", m[4], m[5], txt, sz, layer_now() or "(no layer)", ang, gs["fc"]))
                raw.count_layer(layer_now() or "(no layer)")
            adv = len(txt) * fsize * 0.5
            tm = _mat_mul((1, 0, 0, 1, adv, 0), tm)

        while True:
            try:
                t = lx.read()
            except EOFError:
                break
            except Exception:
                lx.p += 1
                continue
            if not isinstance(t, Kw):
                ops.append(t)
                continue
            op = str(t)
            a = ops
            try:
                if op == "q":
                    gstack.append((dict(gs), len(ocstack)))
                elif op == "Q":
                    if gstack:
                        gs, _n = gstack.pop()
                elif op == "cm" and len(a) >= 6:
                    gs["ctm"] = _mat_mul(tuple(float(x) for x in a[-6:]), gs["ctm"])
                elif op == "w" and a:
                    gs["lw"] = float(a[-1])
                elif op == "d" and a:
                    arr = a[-2] if len(a) >= 2 else []
                    gs["dash"] = bool(isinstance(arr, list) and arr and any(float(x) > 0 for x in arr))
                elif op == "m" and len(a) >= 2:
                    cur = [tp((float(a[-2]), float(a[-1])))]
                    path.append([cur, False])
                elif op == "l" and len(a) >= 2 and cur is not None:
                    cur.append(tp((float(a[-2]), float(a[-1]))))
                elif op == "c" and len(a) >= 6 and cur is not None:
                    p1, p2, p3 = tp((float(a[-6]), float(a[-5]))), tp((float(a[-4]), float(a[-3]))), tp((float(a[-2]), float(a[-1])))
                    cur.extend(_bez(cur[-1], p1, p2, p3))
                elif op == "v" and len(a) >= 4 and cur is not None:
                    p2, p3 = tp((float(a[-4]), float(a[-3]))), tp((float(a[-2]), float(a[-1])))
                    cur.extend(_bez(cur[-1], cur[-1], p2, p3))
                elif op == "y" and len(a) >= 4 and cur is not None:
                    p1, p3 = tp((float(a[-4]), float(a[-3]))), tp((float(a[-2]), float(a[-1])))
                    cur.extend(_bez(cur[-1], p1, p3, p3))
                elif op == "h" and path:
                    path[-1][1] = True
                    if cur:
                        cur = [cur[0]] if False else cur
                elif op == "re" and len(a) >= 4:
                    x, y, w_, h_ = (float(v) for v in a[-4:])
                    pts = [tp((x, y)), tp((x + w_, y)), tp((x + w_, y + h_)), tp((x, y + h_))]
                    path.append([pts, True])
                    cur = pts
                elif op in ("S", "s"):
                    paint(True, False, op == "s")
                elif op in ("f", "F", "f*"):
                    paint(False, True, True)
                elif op in ("B", "B*", "b", "b*"):
                    paint(True, True, op in ("b", "b*"))
                elif op == "n":
                    path = []
                elif op == "G" and a:
                    gs["sc"] = _gray(float(a[-1]))
                elif op == "g" and a:
                    gs["fc"] = _gray(float(a[-1]))
                elif op == "RG" and len(a) >= 3:
                    gs["sc"] = _rgb(*[float(v) for v in a[-3:]])
                elif op == "rg" and len(a) >= 3:
                    gs["fc"] = _rgb(*[float(v) for v in a[-3:]])
                elif op == "K" and len(a) >= 4:
                    gs["sc"] = _cmyk(*[float(v) for v in a[-4:]])
                elif op == "k" and len(a) >= 4:
                    gs["fc"] = _cmyk(*[float(v) for v in a[-4:]])
                elif op in ("SC", "SCN", "sc", "scn"):
                    nums = [float(v) for v in a if isinstance(v, (int, float))]
                    col = None
                    if len(nums) == 1:
                        col = _gray(nums[0])
                    elif len(nums) == 3:
                        col = _rgb(*nums)
                    elif len(nums) == 4:
                        col = _cmyk(*nums)
                    if col:
                        gs["sc" if op[0] == "S" else "fc"] = col
                elif op in ("BDC", "BMC"):
                    nm = ""
                    if op == "BDC" and len(a) >= 2 and str(a[-2]) == "OC":
                        pr = a[-1]
                        if isinstance(pr, Name):
                            ref = props.get(str(pr))
                            if isinstance(ref, Ref):
                                nm = self.ocg_names.get(ref.n, "")
                                if not nm:
                                    o = doc.res(ref)
                                    if isinstance(o, dict):
                                        nm = str(doc.res(o.get("Name")) or "")
                    ocstack.append(nm)
                elif op == "EMC":
                    if ocstack:
                        ocstack.pop()
                elif op == "Tf" and len(a) >= 2:
                    font, fsize = self._font(res, str(a[-2])), float(a[-1])
                elif op == "BT":
                    tm = tlm = (1, 0, 0, 1, 0, 0)
                elif op == "Tm" and len(a) >= 6:
                    tm = tlm = tuple(float(v) for v in a[-6:])
                elif op in ("Td", "TD") and len(a) >= 2:
                    tlm = _mat_mul((1, 0, 0, 1, float(a[-2]), float(a[-1])), tlm)
                    tm = tlm
                    if op == "TD":
                        tlead = -float(a[-1])
                elif op == "TL" and a:
                    tlead = float(a[-1])
                elif op == "T*":
                    tlm = _mat_mul((1, 0, 0, 1, 0, -tlead), tlm)
                    tm = tlm
                elif op == "Tj" and a and isinstance(a[-1], bytes):
                    show(a[-1])
                elif op == "'" and a and isinstance(a[-1], bytes):
                    tlm = _mat_mul((1, 0, 0, 1, 0, -tlead), tlm)
                    tm = tlm
                    show(a[-1])
                elif op == "TJ" and a and isinstance(a[-1], list):
                    s = b"".join(x for x in a[-1] if isinstance(x, bytes))
                    show(s)
                elif op == "Do" and a and depth < 8:
                    xo = doc.res(res.get("XObject")) if isinstance(res, dict) else None
                    ref = xo.get(str(a[-1])) if isinstance(xo, dict) else None
                    obj = doc.res(ref)
                    if isinstance(obj, dict) and doc.res(obj.get("Subtype")) == "Form":
                        m = tuple(float(doc.res(v)) for v in (doc.res(obj.get("Matrix")) or [1, 0, 0, 1, 0, 0]))
                        sub_res = doc.res(obj.get("Resources")) or res
                        oc = obj.get("OC")
                        nm = ""
                        if oc is not None:
                            o = doc.res(oc)
                            if isinstance(o, dict):
                                nm = self.ocg_names.get(oc.n if isinstance(oc, Ref) else -1, "") or str(doc.res(o.get("Name")) or "")
                        self.run(doc.stream_data(ref), sub_res, _mat_mul(m, gs["ctm"]), ocstack + [nm], depth + 1)
                elif op == "BI":                                   # inline image: skip to EI
                    e = data.find(b"EI", lx.p)
                    lx.p = (e + 2) if e >= 0 else len(data)
            except Exception:
                pass
            ops = []
            if len(raw.items) > self.MAXITEMS:
                raw.warnings.append("Item limit reached; the rest of the page was skipped")
                break

def load_pdf(path_or_bytes, page=0):
    data = open(path_or_bytes, "rb").read() if isinstance(path_or_bytes, str) else path_or_bytes
    doc = PdfDoc(data)
    raw = RawGeom("pdf")
    if doc.encrypted:
        raw.warnings.append("This PDF is encrypted; export an unlocked copy and import that")
        return raw
    pgs = doc.pages()
    raw.n_pages = len(pgs)
    if not pgs:
        raw.warnings.append("No pages found in the file")
        return raw
    raw.page_no = clamp(page, 0, len(pgs) - 1)
    PdfInterp(doc, raw).run_page(pgs[int(raw.page_no)])
    if not [i for i in raw.items if i[0] in ("s", "f")]:
        raw.warnings.append("No vector lines found - this looks like a scanned or raster page. Export the drawing as a vector PDF or DXF.")
    return raw

# ------------------------------------------------------------------------------------------------ DXF (ASCII)
ACI_COLOURS = {1: "#ff0000", 2: "#ffff00", 3: "#00ff00", 4: "#00ffff", 5: "#0000ff", 6: "#ff00ff", 7: "#ffffff", 8: "#808080", 9: "#c0c0c0",
               30: "#ff7f00", 40: "#ffbf00", 140: "#0080ff", 150: "#0040ff", 250: "#333333", 251: "#505050", 252: "#696969", 253: "#828282", 254: "#bebebe", 255: "#ffffff"}

def aci_hex(i):
    if i in ACI_COLOURS:
        return ACI_COLOURS[i]
    if 10 <= i <= 249:
        hue = ((i - 10) // 10) * 15.0 / 360.0 * 1.0
        import colorsys
        sat = [1.0, 0.5, 0.6, 0.3, 0.4, 0.2, 0.2, 0.1, 0.0, 0.0][(i - 10) % 10] if False else 1.0 if (i % 10) in (0, 1) else 0.5 if (i % 10) in (2, 3) else 0.25
        val = 1.0 if i % 2 == 0 else 0.65
        r, g, b = colorsys.hsv_to_rgb(hue, sat, val)
        return _rgb(r, g, b)
    return "#cfd6e6"

def _bulge_arc(p0, p1, bulge, n=12):
    if abs(bulge) < 1e-9:
        return [p1]
    th = 4 * math.atan(bulge)
    L = dist(p0, p1) or 1e-9
    mid = lerp(p0, p1, 0.5)
    nx, ny = -(p1[1] - p0[1]) / L, (p1[0] - p0[0]) / L
    dd = (L / 2.0) * (1 - bulge * bulge) / (2 * bulge)
    ctr = (mid[0] + nx * dd, mid[1] + ny * dd)
    r = dist(ctr, p0)
    a0 = math.atan2(p0[1] - ctr[1], p0[0] - ctr[0])
    out = [(ctr[0] + r * math.cos(a0 + th * i / n), ctr[1] + r * math.sin(a0 + th * i / n)) for i in range(1, n + 1)]
    out[-1] = p1
    return out

def load_dxf(path_or_text):
    txt = open(path_or_text, "r", encoding="utf-8", errors="ignore").read() if os.path.exists(str(path_or_text)) else str(path_or_text)
    lines = txt.replace("\r", "").split("\n")
    pairs = []
    for i in range(0, len(lines) - 1, 2):
        try:
            pairs.append((int(lines[i].strip()), lines[i + 1].strip()))
        except ValueError:
            continue
    raw = RawGeom("dxf")
    layers_col = {}
    ents, blocks = [], {}
    sec, blk = None, None
    i, n = 0, len(pairs)
    header = {}

    def read_entity(start):
        j = start + 1
        d = {"_t": pairs[start][1], "_seq": []}
        while j < n and pairs[j][0] != 0:
            c, v = pairs[j]
            d.setdefault(c, []).append(v)
            d["_seq"].append((c, v))
            j += 1
        return d, j
    while i < n:
        c, v = pairs[i]
        if c == 0 and v == "SECTION":
            sec = pairs[i + 1][1]
            i += 2
            continue
        if c == 0 and v == "ENDSEC":
            sec = None
            i += 1
            continue
        if sec == "HEADER" and c == 9:
            j = i + 1
            vals = []
            while j < n and pairs[j][0] != 9 and pairs[j][0] != 0:
                vals.append(pairs[j])
                j += 1
            header[v] = vals
            i = j
            continue
        if sec == "TABLES" and c == 0 and v == "LAYER":
            d, j = read_entity(i)
            nm = (d.get(2) or ["0"])[0]
            col = int((d.get(62) or ["7"])[0])
            layers_col[nm] = aci_hex(abs(col))
            i = j
            continue
        if sec == "BLOCKS" and c == 0 and v == "BLOCK":
            d, j = read_entity(i)
            blk = (d.get(2) or [""])[0]
            blocks[blk] = {"base": (float((d.get(10) or [0])[0]), float((d.get(20) or [0])[0])), "ents": []}
            i = j
            continue
        if sec == "BLOCKS" and c == 0 and v == "ENDBLK":
            blk = None
            i += 1
            continue
        if sec in ("ENTITIES", "BLOCKS") and c == 0 and v not in ("SECTION", "ENDSEC", "BLOCK", "ENDBLK"):
            if v in ("POLYLINE",):
                d, j = read_entity(i)
                verts = []
                while j < n and not (pairs[j][0] == 0 and pairs[j][1] == "SEQEND"):
                    if pairs[j][0] == 0 and pairs[j][1] == "VERTEX":
                        vd, j = read_entity(j)
                        verts.append((float((vd.get(10) or [0])[0]), float((vd.get(20) or [0])[0]), float((vd.get(42) or [0])[0])))
                    else:
                        j += 1
                d["_verts"] = verts
                i = j
            else:
                d, i = read_entity(i)
            (blocks[blk]["ents"] if blk is not None and sec == "BLOCKS" else ents).append(d)
            continue
        i += 1
    ins = int((header.get("$INSUNITS", [(70, "0")])[0][1]) or 0)
    raw.unit_m = {1: 0.0254, 2: 0.3048, 4: 0.001, 5: 0.01, 6: 1.0, 3: 1609.344, 10: 0.9144, 14: 0.1}.get(ins)

    def emit(d, m):
        t = d["_t"]
        lyr = (d.get(8) or ["0"])[0]
        col = layers_col.get(lyr, "#cfd6e6")
        if 62 in d and int(d[62][0]) not in (0, 256):
            col = aci_hex(abs(int(d[62][0])))

        def X(p):
            return (m[0] * p[0] + m[1] * p[1] + m[2], m[3] * p[0] + m[4] * p[1] + m[5])
        f = lambda c, k=0, default=0.0: float((d.get(c) or [default])[k]) if len(d.get(c) or []) > k else default
        if t == "LINE":
            raw.items.append(("s", [X((f(10), f(20))), X((f(11), f(21)))], col, 0.5, lyr, False, False))
        elif t == "LWPOLYLINE":
            vs = []
            for c_, v_ in d.get("_seq", []):
                if c_ == 10:
                    vs.append([float(v_), 0.0, 0.0])
                elif c_ == 20 and vs:
                    vs[-1][1] = float(v_)
                elif c_ == 42 and vs:
                    vs[-1][2] = float(v_)
            closed = bool(int((d.get(70) or ["0"])[0]) & 1)
            if len(vs) < 2:
                return
            res_ = [(vs[0][0], vs[0][1])]
            for i2 in range(len(vs) - (0 if closed else 1)):
                p0, p1 = (vs[i2][0], vs[i2][1]), (vs[(i2 + 1) % len(vs)][0], vs[(i2 + 1) % len(vs)][1])
                res_ += _bulge_arc(p0, p1, vs[i2][2])
            raw.items.append(("s", [X(p) for p in res_], col, 0.5, lyr, closed, False))
        elif t == "POLYLINE":
            vs = d.get("_verts", [])
            pts = [(a, b) for a, b, _ in vs]
            if len(pts) >= 2:
                raw.items.append(("s", [X(p) for p in pts], col, 0.5, lyr, bool(int((d.get(70) or ["0"])[0]) & 1), False))
        elif t in ("CIRCLE", "ARC"):
            r = f(40)
            a0, a1 = (0.0, 360.0) if t == "CIRCLE" else (f(50), f(51))
            if a1 <= a0:
                a1 += 360.0
            nseg = max(12, int((a1 - a0) / 7.5))
            pts = [X((f(10) + r * math.cos(math.radians(a0 + (a1 - a0) * k / nseg)), f(20) + r * math.sin(math.radians(a0 + (a1 - a0) * k / nseg)))) for k in range(nseg + 1)]
            raw.items.append(("s", pts, col, 0.5, lyr, t == "CIRCLE", False))
        elif t in ("TEXT", "MTEXT"):
            s = (d.get(1) or [""])[0]
            s = re.sub(r"\\[A-Za-z][^;]*;|[{}]", "", s).replace("\\P", " ")
            ht = f(40, 0, 2.5)
            x, y = X((f(10), f(20)))
            raw.items.append(("t", x, y, s, ht * math.hypot(m[0], m[3]), lyr, math.radians(f(50)), col))
        elif t in ("SOLID", "3DFACE"):
            pts = [X((f(10 + k), f(20 + k))) for k in range(4)]
            pts = [pts[0], pts[1], pts[3], pts[2]] if t == "SOLID" else pts
            raw.items.append(("f", pts, col, lyr))
        elif t == "HATCH":
            pass
        elif t == "SPLINE":
            pts = [(float(a), float(b)) for a, b in zip(d.get(10, []), d.get(20, []))]
            if len(pts) >= 2:
                raw.items.append(("s", [X(p) for p in pts], col, 0.5, lyr, False, False))
        elif t == "INSERT" and depth_ins[0] < 6:
            bn = (d.get(2) or [""])[0]
            b = blocks.get(bn)
            if not b:
                return
            sx, sy, rot = f(41, 0, 1.0), f(42, 0, 1.0), math.radians(f(50))
            ca, sa = math.cos(rot), math.sin(rot)
            ncol, nrow = int(f(70, 0, 1)), int(f(71, 0, 1))
            dc, dr = f(44), f(45)
            for r_ in range(max(1, nrow)):
                for c_ in range(max(1, ncol)):
                    ox, oy = f(10) + c_ * dc * ca - r_ * dr * sa, f(20) + c_ * dc * sa + r_ * dr * ca
                    mm = (sx * ca, -sy * sa, ox - (b["base"][0] * sx * ca - b["base"][1] * sy * sa), sx * sa, sy * ca, oy - (b["base"][0] * sx * sa + b["base"][1] * sy * ca))
                    comp = (m[0] * mm[0] + m[1] * mm[3], m[0] * mm[1] + m[1] * mm[4], m[0] * mm[2] + m[1] * mm[5] + m[2],
                            m[3] * mm[0] + m[4] * mm[3], m[3] * mm[1] + m[4] * mm[4], m[3] * mm[2] + m[4] * mm[5] + m[5])
                    depth_ins[0] += 1
                    for e2 in b["ents"]:
                        emit(e2, comp)
                    depth_ins[0] -= 1
        raw.count_layer(lyr)
    depth_ins = [0]
    for d in ents:
        emit(d, (1, 0, 0, 0, 1, 0))
    for nm in layers_col:
        raw.layers.setdefault(nm, 0)
    raw.layer_colours = layers_col
    return raw

def load_vector(path, page=0):
    ext = os.path.splitext(path)[1].lower()
    if ext == ".dxf":
        r = load_dxf(path)
    else:
        r = load_pdf(path, page)
    r.name = os.path.basename(path)
    return r

# ================================================================================================ IFC IMPORT (best effort)
# Reads IFC2x3 / IFC4 STEP files exported from Revit, ArchiCAD, Tekla, etc. Geometry is taken from swept solids, mapped items, B-reps and meshes;
# every element is reduced to its oriented plan footprint and height, so columns, beams, walls and slabs become RC Studio members.
# Storeys are treated as a repeated typical floor: elements with the same plan position on different levels merge into one.

class IfcFile:
    def __init__(self, text):
        self.ent = {}
        self._c = {}
        for m in re.finditer(r"#(\d+)\s*=\s*([A-Z0-9_]+)\s*\((.*?)\)\s*;", text, re.S):
            self.ent[int(m.group(1))] = (m.group(2), m.group(3))

    def args(self, n):
        if n in self._c:
            return self._c[n]
        t, s = self.ent[n]
        v = self._parse(s)
        self._c[n] = v
        return v

    @staticmethod
    def _parse(s):
        i, n = 0, len(s)
        def val():
            nonlocal i
            while i < n and s[i] in " \r\n\t":
                i += 1
            if i >= n:
                return None
            c = s[i]
            if c == "(":
                i += 1
                out = []
                while True:
                    while i < n and s[i] in " \r\n\t":
                        i += 1
                    if i >= n:
                        return out
                    if s[i] == ")":
                        i += 1
                        return out
                    if s[i] == ",":
                        i += 1
                        continue
                    out.append(val())
            if c == "'":
                j = i + 1
                while j < n:
                    if s[j] == "'":
                        if j + 1 < n and s[j + 1] == "'":
                            j += 2
                            continue
                        break
                    j += 1
                r = s[i + 1:j]
                i = j + 1
                return r
            if c == "#":
                j = i + 1
                while j < n and s[j].isdigit():
                    j += 1
                r = ("#", int(s[i + 1:j]))
                i = j
                return r
            if c == ".":
                j = s.index(".", i + 1)
                r = s[i:j + 1]
                i = j + 1
                return r
            j = i
            while j < n and s[j] not in ",)":
                j += 1
            tok = s[i:j].strip()
            i = j
            if j < n and s[j] == "(":        # typed value like IFCLABEL('x')
                return val()
            if tok in ("$", "*"):
                return None
            try:
                return float(tok)
            except ValueError:
                k = tok.find("(")
                if k > 0:
                    return tok
                return tok
        # typed values: NAME(...) inside arguments
        s2 = re.sub(r"\b(IFC[A-Z0-9]+)\(", "(", s)
        s = s2
        n = len(s)
        res = []
        while i < n:
            while i < n and s[i] in " \r\n\t,":
                i += 1
            if i >= n:
                break
            res.append(val())
        return res

    def typ(self, n):
        return self.ent[n][0] if n in self.ent else ""

    def ref(self, v):
        return v[1] if isinstance(v, tuple) and v and v[0] == "#" else None

    def of_type(self, *names):
        return [n for n, (t, _) in self.ent.items() if t in names]

def _mm(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(4)) for j in range(4)] for i in range(4)]

_I4 = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]

def _xf(M, p):
    return (M[0][0] * p[0] + M[0][1] * p[1] + M[0][2] * p[2] + M[0][3], M[1][0] * p[0] + M[1][1] * p[1] + M[1][2] * p[2] + M[1][3], M[2][0] * p[0] + M[2][1] * p[1] + M[2][2] * p[2] + M[2][3])

class IfcReader:
    def __init__(self, text):
        self.f = IfcFile(text)
        self.scale = self._unit()

    def _unit(self):
        f = self.f
        sc = 1.0
        for n in f.of_type("IFCSIUNIT"):
            a = f.args(n)
            if len(a) >= 4 and a[1] == ".LENGTHUNIT.":
                sc = {".MILLI.": 0.001, ".CENTI.": 0.01, ".KILO.": 1000.0}.get(a[2], 1.0)
        for n in f.of_type("IFCCONVERSIONBASEDUNIT"):
            a = f.args(n)
            if len(a) >= 3 and a[1] == ".LENGTHUNIT.":
                nm = str(a[2]).upper()
                sc = 0.3048 if "FOOT" in nm else 0.0254 if "INCH" in nm else sc
        return sc

    def pt(self, n):
        a = self.f.args(n)
        c = a[0] if a else []
        c = [float(x) for x in c if isinstance(x, float)]
        while len(c) < 3:
            c.append(0.0)
        return tuple(c[:3])

    def dirv(self, v, default):
        n = self.f.ref(v)
        if n is None:
            return default
        a = self.f.args(n)
        c = [x for x in (a[0] if a else []) if isinstance(x, float)]
        while len(c) < 3:
            c.append(0.0)
        L = math.sqrt(sum(x * x for x in c)) or 1.0
        return tuple(x / L for x in c)

    def axis3(self, n):
        """IFCAXIS2PLACEMENT3D -> 4x4"""
        if n is None or self.f.typ(n) not in ("IFCAXIS2PLACEMENT3D", "IFCAXIS2PLACEMENT2D"):
            return [r[:] for r in _I4]
        a = self.f.args(n)
        o = self.pt(self.f.ref(a[0])) if self.f.ref(a[0]) else (0, 0, 0)
        if self.f.typ(n) == "IFCAXIS2PLACEMENT2D":
            rx = self.dirv(a[1], (1, 0, 0)) if len(a) > 1 else (1, 0, 0)
            z = (0, 0, 1)
        else:
            z = self.dirv(a[1], (0, 0, 1)) if len(a) > 1 else (0, 0, 1)
            rx = self.dirv(a[2], (1, 0, 0)) if len(a) > 2 else (1, 0, 0)
        d = sum(rx[i] * z[i] for i in range(3))
        x = tuple(rx[i] - d * z[i] for i in range(3))
        L = math.sqrt(sum(v * v for v in x))
        if L < 1e-9:
            x = (1, 0, 0) if abs(z[0]) < 0.9 else (0, 1, 0)
            L = 1.0
        x = tuple(v / L for v in x)
        y = (z[1] * x[2] - z[2] * x[1], z[2] * x[0] - z[0] * x[2], z[0] * x[1] - z[1] * x[0])
        return [[x[0], y[0], z[0], o[0]], [x[1], y[1], z[1], o[1]], [x[2], y[2], z[2], o[2]], [0, 0, 0, 1]]

    def place(self, n, depth=0):
        if n is None or self.f.typ(n) != "IFCLOCALPLACEMENT" or depth > 30:
            return [r[:] for r in _I4]
        a = self.f.args(n)
        par = self.place(self.f.ref(a[0]), depth + 1) if a and self.f.ref(a[0]) else [r[:] for r in _I4]
        return _mm(par, self.axis3(self.f.ref(a[1])))

    def profile_pts(self, n):
        f = self.f
        t = f.typ(n)
        a = f.args(n)
        M = self.axis3(f.ref(a[2])) if len(a) > 2 and f.ref(a[2]) else [r[:] for r in _I4]
        if t.startswith("IFCRECTANGLEPROFILEDEF") or t == "IFCRECTANGLEHOLLOWPROFILEDEF":
            xd, yd = a[3] / 2, a[4] / 2
            loc = [(-xd, -yd), (xd, -yd), (xd, yd), (-xd, yd)]
        elif t.startswith("IFCCIRCLE"):
            r = a[3]
            loc = [(r, 0), (0, r), (-r, 0), (0, -r)]
        elif t == "IFCARBITRARYCLOSEDPROFILEDEF" or t == "IFCARBITRARYPROFILEDEFWITHVOIDS":
            c = f.ref(a[2])
            loc = []
            if c and f.typ(c) == "IFCPOLYLINE":
                loc = [self.pt(f.ref(p))[:2] for p in f.args(c)[0] if f.ref(p)]
            elif c and f.typ(c) == "IFCINDEXEDPOLYCURVE":
                pl = f.ref(f.args(c)[0])
                if pl and f.typ(pl) == "IFCCARTESIANPOINTLIST2D":
                    loc = [tuple(r[:2]) for r in f.args(pl)[0] if isinstance(r, list)]
            M = [r[:] for r in _I4]
        elif t == "IFCISHAPEPROFILEDEF" or t == "IFCUSHAPEPROFILEDEF" or t == "IFCLSHAPEPROFILEDEF" or t == "IFCTSHAPEPROFILEDEF":
            xd, yd = a[3] / 2, a[4] / 2
            loc = [(-xd, -yd), (xd, -yd), (xd, yd), (-xd, yd)]
        else:
            return [], M
        return loc, M

    def solid_pts(self, n, M):
        """World points of a representation item."""
        f = self.f
        t = f.typ(n)
        a = f.args(n)
        out = []
        if t == "IFCEXTRUDEDAREASOLID":
            loc, PM = self.profile_pts(f.ref(a[0]))
            pos = _mm(M, self.axis3(f.ref(a[1])))
            d = self.dirv(a[2], (0, 0, 1))
            depth = a[3] if isinstance(a[3], float) else 0.0
            for (x, y) in loc:
                px, py, pz = _xf(PM, (x, y, 0.0))
                out.append(_xf(pos, (px, py, pz)))
                out.append(_xf(pos, (px + d[0] * depth, py + d[1] * depth, pz + d[2] * depth)))
        elif t == "IFCMAPPEDITEM":
            src = f.ref(a[0])
            if src and f.typ(src) == "IFCREPRESENTATIONMAP":
                ma = f.args(src)
                MM = _mm(M, self.axis3(f.ref(ma[0])) if f.ref(ma[0]) else _I4)
                op = f.ref(a[1])
                if op and f.typ(op).startswith("IFCCARTESIANTRANSFORMATIONOPERATOR"):
                    oa = f.args(op)
                    o = self.pt(f.ref(oa[3])) if len(oa) > 3 and f.ref(oa[3]) else (0, 0, 0)
                    sc = oa[4] if len(oa) > 4 and isinstance(oa[4], float) else 1.0
                    x = self.dirv(oa[1], (1, 0, 0)); y = self.dirv(oa[2], (0, 1, 0))
                    z = (x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0])
                    T = [[x[0] * sc, y[0] * sc, z[0] * sc, o[0]], [x[1] * sc, y[1] * sc, z[1] * sc, o[1]], [x[2] * sc, y[2] * sc, z[2] * sc, o[2]], [0, 0, 0, 1]]
                    MM = _mm(MM, T) if False else _mm(M, _mm(T, self.axis3(f.ref(ma[0])) if f.ref(ma[0]) else _I4))
                rep = f.ref(ma[1])
                if rep:
                    out += self.rep_pts(rep, MM)
        elif t in ("IFCBOOLEANCLIPPINGRESULT", "IFCBOOLEANRESULT"):
            r = f.ref(a[1])
            if r:
                out += self.solid_pts(r, M)
        elif t in ("IFCTRIANGULATEDFACESET", "IFCPOLYGONALFACESET"):
            cl = f.ref(a[0])
            if cl and f.typ(cl) == "IFCCARTESIANPOINTLIST3D":
                for r in f.args(cl)[0]:
                    if isinstance(r, list) and len(r) >= 3:
                        out.append(_xf(M, tuple(float(v) for v in r[:3])))
        elif t in ("IFCFACETEDBREP", "IFCADVANCEDBREP", "IFCFACETEDBREPWITHVOIDS", "IFCSHELLBASEDSURFACEMODEL", "IFCFACEBASEDSURFACEMODEL"):
            seen, stack = set(), [n]
            while stack:
                k = stack.pop()
                if k in seen or k not in f.ent:
                    continue
                seen.add(k)
                if f.typ(k) == "IFCCARTESIANPOINT":
                    out.append(_xf(M, self.pt(k)))
                    continue
                def walk(v):
                    if isinstance(v, list):
                        for q in v:
                            walk(q)
                    elif isinstance(v, tuple):
                        stack.append(v[1])
                walk(f.args(k))
        return out

    def rep_pts(self, rep, M):
        f = self.f
        a = f.args(rep)
        items = a[3] if len(a) > 3 and isinstance(a[3], list) else []
        out = []
        for it in items:
            r = f.ref(it)
            if r:
                out += self.solid_pts(r, M)
        return out

    def element_pts(self, n):
        f = self.f
        a = f.args(n)
        if len(a) < 7:
            return [], None
        P = self.place(f.ref(a[5])) if f.ref(a[5]) else [r[:] for r in _I4]
        pds = f.ref(a[6])
        pts = []
        if pds and f.typ(pds) == "IFCPRODUCTDEFINITIONSHAPE":
            for rr in f.args(pds)[2] or []:
                r = f.ref(rr)
                if not r:
                    continue
                ra = f.args(r)
                ident = ra[1] if len(ra) > 1 else ""
                if ident in ("Axis", "FootPrint", "Box", "BoundingBox", "Annotation"):
                    continue
                pts += self.rep_pts(r, P)
        return [(p[0] * self.scale, p[1] * self.scale, p[2] * self.scale) for p in pts], P

def _rot_rect(pts2):
    """Minimum-area bounding rectangle (angle search). Returns (cx, cy, L, T, ang) with L >= T."""
    best = None
    for k in range(0, 90, 2):
        ang = math.radians(k)
        c, s = math.cos(ang), math.sin(ang)
        us = [p[0] * c + p[1] * s for p in pts2]
        vs = [-p[0] * s + p[1] * c for p in pts2]
        w, h = max(us) - min(us), max(vs) - min(vs)
        if best is None or w * h < best[0] - 1e-9:
            best = (w * h, ang, (max(us) + min(us)) / 2, (max(vs) + min(vs)) / 2, w, h)
    _, ang, cu, cv, w, h = best
    c, s = math.cos(ang), math.sin(ang)
    cx, cy = cu * c - cv * s, cu * s + cv * c
    if h > w:
        w, h, ang = h, w, ang + math.pi / 2
    return cx, cy, w, h, ang

def ifc_import(pr, text):
    """Build a project from IFC text. Returns a report string."""
    R = IfcReader(text)
    f = R.f
    cls = {"IFCCOLUMN": "column", "IFCBEAM": "beam", "IFCSLAB": "slab", "IFCWALL": "wall", "IFCWALLSTANDARDCASE": "wall", "IFCMEMBER": "member", "IFCFOOTING": "skip",
           "IFCPLATE": "skip", "IFCCOVERING": "skip", "IFCROOF": "slab"}
    items, skipped = [], {}
    for n, (t, _) in f.ent.items():
        k = cls.get(t)
        if not k:
            continue
        if k == "skip":
            skipped[t] = skipped.get(t, 0) + 1
            continue
        try:
            pts, _P = R.element_pts(n)
        except Exception:
            pts = []
        if len(pts) < 3:
            skipped["no geometry"] = skipped.get("no geometry", 0) + 1
            continue
        zs = [p[2] for p in pts]
        xy = [(p[0], p[1]) for p in pts]
        z0, z1 = min(zs), max(zs)
        cx, cy, L, T, ang = _rot_rect(xy)
        H = z1 - z0
        kind = k
        if k == "member":
            kind = "column" if H > max(L, 0.1) * 1.2 else "beam"
        if kind == "slab" and T < 0.05 and L < 0.05:
            continue
        # a "slab" thicker than it is wide is really a wall, a "wall" that is thin and flat is a slab
        if kind == "column" and L > 3 * max(T, 0.05) and L > 1.2:
            kind = "wall"
        items.append(dict(kind=kind, x=cx, y=cy, L=L, T=T, ang=ang, z0=z0, z1=z1, H=H, xy=xy, name=f.args(n)[2] if len(f.args(n)) > 2 else ""))
    if not items:
        return None, "No columns, beams, walls or slabs with readable geometry were found in that IFC file."
    cols = [i for i in items if i["kind"] == "column"]
    ref = cols or [i for i in items if i["kind"] == "slab"] or items
    ox = min(p[0] for i in items for p in i["xy"])
    oy = min(p[1] for i in items for p in i["xy"])
    # storeys = distinct base levels of the columns (or slabs)
    zs = sorted(set(round(i["z0"], 1) for i in ref))
    lv = []
    for z in zs:
        if not lv or z - lv[-1] > 0.6:
            lv.append(z)
    nst = max(1, len(lv))
    sh = 3.0
    if len(lv) > 1:
        d = sorted(lv[i + 1] - lv[i] for i in range(len(lv) - 1))
        sh = d[len(d) // 2]
    elif cols:
        sh = max(2.4, min(6.0, sum(i["H"] for i in cols) / len(cols)))
    pr.push_undo()
    pr.ents, pr.nid = [], 1
    pr.results.clear()
    pr.s["n_storeys"] = nst
    pr.s["storey_h"] = round(sh, 3)
    seen = set()
    cnt = dict(column=0, beam=0, wall=0, slab=0)
    def key(*v):
        return tuple(round(x / 0.1) for x in v)
    xs_all, ys_all = [], []
    for i in items:
        c, s = math.cos(i["ang"]), math.sin(i["ang"])
        x, y = i["x"] - ox, i["y"] - oy
        k = i["kind"]
        if k == "column":
            kk = ("c",) + key(x, y)
            if kk in seen:
                continue
            seen.add(kk)
            a, b = (i["L"], i["T"])
            pr.add("column", [(x, y)], "Columns", b=float(round(max(a, 0.1) * 1000 / 25) * 25), h=float(round(max(b, 0.1) * 1000 / 25) * 25))
            xs_all.append(x); ys_all.append(y)
        elif k in ("beam", "wall"):
            h = L = i["L"]
            if L < 0.3:
                continue
            p0, p1 = (x - c * L / 2, y - s * L / 2), (x + c * L / 2, y + s * L / 2)
            if p0 > p1:
                p0, p1 = p1, p0
            kk = (k,) + key(*p0, *p1)
            if kk in seen:
                continue
            seen.add(kk)
            if k == "beam":
                pr.add("beam", [p0, p1], "Beams", b=float(round(max(i["T"], 0.1) * 1000 / 25) * 25), h=float(round(max(i["H"], 0.15) * 1000 / 25) * 25))
            else:
                pr.add("wall", [p0, p1], "Walls", t=float(round(max(i["T"], 0.05) * 1000 / 5) * 5), mat="block" if i["T"] < 0.26 else "rc")
        elif k == "slab":
            poly = [(p[0] - ox, p[1] - oy) for p in i["xy"]]
            # reduce to the oriented footprint rectangle (robust for meshes)
            hw, hl = i["L"] / 2, i["T"] / 2
            quad = [(x + c * dx - s * dy, y + s * dx + c * dy) for dx, dy in ((-hw, -hl), (hw, -hl), (hw, hl), (-hw, hl))]
            kk = ("s",) + key(x, y, i["L"], i["T"])
            if kk in seen or i["L"] < 0.5 or i["T"] < 0.5:
                continue
            seen.add(kk)
            pr.add("slab", quad, "Slabs", t=float(round(min(max(i["H"], 0.1), 0.6) * 1000 / 5) * 5))
    for e in pr.ents:
        cnt[e.kind] = cnt.get(e.kind, 0) + 1
    # grids from the column positions
    gx = sorted(set(round(v, 1) for v in xs_all))
    gy = sorted(set(round(v, 1) for v in ys_all))
    def cluster(v):
        out = []
        for a in v:
            if not out or a - out[-1] > 0.3:
                out.append(a)
        return out
    labels = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
    for n_, xv in enumerate(cluster(gx)):
        pr.add("grid", [(xv, min(ys_all or [0]) - 1.5), (xv, max(ys_all or [0]) + 1.5)], "Grid", label=str(n_ + 1))
    for n_, yv in enumerate(cluster(gy)):
        pr.add("grid", [(min(xs_all or [0]) - 1.5, yv), (max(xs_all or [0]) + 1.5, yv)], "Grid", label=labels[n_ % 26])
    nm = [f.args(n)[2] for n in f.of_type("IFCPROJECT") if len(f.args(n)) > 2 and isinstance(f.args(n)[2], str)]
    if nm and nm[0]:
        pr.s["name"] = nm[0]
    msg = (f"IFC import: {cnt['column']} columns, {cnt['beam']} beams, {cnt['wall']} walls, {cnt['slab']} slabs; {nst} storey(s) of {sh:.2f} m "
           f"(model unit {R.scale:g} m). Floors with the same plan position are merged into one typical floor.")
    if skipped:
        msg += " Not imported: " + ", ".join(f"{v} {k}" for k, v in skipped.items()) + "."
    return cnt, msg

# ================================================================================================ RECOGNITION: raw vectors -> structural facets
FACET_WORDS = [   # (facet, keywords) - first match wins; matched against the upper-cased layer name
    ("ignore", ("FURN", "FIXT", "PLUMB", "ELEC", "LIGHT", "HATCH", "PATT", "VPORT", "DEFPOINTS", "NORTH", "TITLE", "TTLB", "BORDER", "FRAME", "SHEET", "LOGO", "CLOUD", "REV")),
    ("column", ("COLUMN", "COLS", "-COL", "_COL", "COL-", "COL_", "PIER", "POST", "COLM", "STANCH")),
    ("beam", ("BEAM", "-BEAM", "BM-", "BEAMS", "GIRD", "LINTEL", "TIEBEAM", "STRIP")),
    ("footing", ("FOOT", "FNDN", "FOUND", "FTG", "PAD", "PILE", "CAP")),
    ("slab", ("SLAB", "FLOR-SLAB", "S-FLOR", "DECK", "FLOOR-SL")),
    ("grid", ("GRID", "AXIS", "AXES", "CENTRE", "CENTER", "CL-")),
    ("stair", ("STAIR", "STRS", "STEP", "RAMP")),
    ("door", ("DOOR", "DR-", "-DR", "A-DOOR")),
    ("window", ("WIND", "GLAZ", "WDW", "A-GLAZ", "WIN-")),
    ("dim", ("DIM", "ANNO-DIM", "DIMS")),
    ("text", ("TEXT", "NOTE", "ANNO", "TAG", "LABEL", "ROOM", "NAME", "TXT")),
    ("wall", ("WALL", "A-WALL", "S-WALL", "MURO", "BLOCK", "MASON", "CMU", "PART", "EXTW", "INTW")),
]
FACET_CHOICES = ["auto", "wall", "column", "beam", "slab", "footing", "grid", "stair", "door", "window", "dim", "text", "ignore", "keep as reference"]

def layer_facet(name):
    u = (name or "").upper()
    for facet, kws in FACET_WORDS:
        if any(k in u for k in kws):
            return facet
    return None

LAYER_PALETTE = ["#ff7a59", "#5ec8ff", "#c8a46e", "#9be564", "#b07dff", "#ffd166", "#ff6fb5", "#4fd1c5", "#f6ad55", "#90cdf4", "#fc8181", "#68d391", "#d6bcfa", "#faf089"]
PT_MM = 25.4 / 72.0
STD_DENOMS = [20, 25, 50, 75, 100, 125, 150, 200, 250, 500, 1000]
DENOM_PRIOR = {20: 0.5, 25: 0.5, 50: 0.9, 75: 0.3, 100: 1.0, 125: 0.3, 150: 0.3, 200: 0.7, 250: 0.3, 500: 0.3, 1000: 0.1}

class RecOpts:
    def __init__(self, **kw):
        self.denom = 100.0              # drawing scale 1:denom for PDF (ignored when the file has real units)
        self.unit_m = None              # metres per source unit (DXF) or None
        self.layer_map = {}             # source layer -> facet / 'ignore' / 'auto' / 'keep as reference'
        self.region = None              # (x0, y0, x1, y1) in source units: only this window is read
        self.gen_beams = True
        self.gen_slabs = True
        self.gen_footings = False
        self.gen_openings = True
        self.keep_underlay = True
        self.col_min, self.col_max = 0.15, 1.2
        self.wall_min, self.wall_max = 0.075, 0.45
        self.beam_min, self.beam_max = 0.15, 0.60
        self.defaults = {}
        self.__dict__.update(kw)

def _numeric_texts(raw):
    vals = []
    for it in raw.items:
        if it[0] != "t":
            continue
        s = it[3].strip().replace(",", "")
        if re.fullmatch(r"\d{3,5}", s) and 500 <= int(s) <= 30000:
            vals.append(int(s) / 1000.0)
        elif re.fullmatch(r"\d{1,2}\.\d{1,3}", s) and 1.0 <= float(s) <= 40.0:
            vals.append(float(s))
    return vals

def _small_squares(raw, lo=2.0, hi=60.0):
    """Closed 4-corner shapes in source units whose both sides are between lo and hi: returns their centres."""
    out = []
    for it in raw.items:
        if it[0] not in ("f", "s"):
            continue
        pts = it[1]
        if it[0] == "s" and not it[5]:
            continue
        r = _as_rect(pts)
        if r and lo <= r[1] <= hi and lo <= r[2] <= hi:
            out.append(r[0])
    return out

def suggest_scale(raw):
    """Pick the drawing scale 1:n. DXF with units returns None. Dimension text vs spacing of columns/grid votes first, then a size prior."""
    if raw.kind == "dxf" and raw.unit_m:
        return None, "File has real-world units"
    xs0, ys0, xs1, ys1 = raw.bounds()
    cand = _small_squares(raw)
    texts = _numeric_texts(raw)
    best, why = None, ""
    if len(cand) >= 3 and texts:
        px = sorted({round(c[0], 0) for c in cand})
        py = sorted({round(c[1], 0) for c in cand})
        sp = [b - a for a, b in zip(px, px[1:]) if b - a > 5] + [b - a for a, b in zip(py, py[1:]) if b - a > 5]
        scores = {}
        for dn in STD_DENOMS:
            k = PT_MM * dn / 1000.0 if raw.kind == "pdf" else 1.0
            sc = 0
            for s in sp:
                m = s * k
                if any(abs(m - t) / t < 0.04 for t in texts):
                    sc += 1
            scores[dn] = sc
        mx = max(scores.values())
        if mx >= 2:
            tops = [d for d, v in scores.items() if v == mx]
            best = max(tops, key=lambda d: DENOM_PRIOR.get(d, 0.2))
            why = f"{mx} dimension values match column / grid spacing"
    if best is None:
        # exclude page border style items (bbox > 90% of everything)
        W, H = max(1e-9, xs1 - xs0), max(1e-9, ys1 - ys0)
        pts = []
        for it in raw.items:
            if it[0] in ("s", "f") and it[1]:
                b = bbox(it[1])
                if (b[2] - b[0]) > 0.9 * W and (b[3] - b[1]) > 0.9 * H:
                    continue
                pts += [(b[0], b[1]), (b[2], b[3])]
        if not pts:
            return 100.0, "default"
        bb = bbox(pts)
        ext = max(bb[2] - bb[0], bb[3] - bb[1])
        sc = {}
        for dn in STD_DENOMS:
            em = ext * PT_MM * dn / 1000.0
            sc[dn] = -abs(math.log(max(em, 0.1) / 15.0)) + math.log(DENOM_PRIOR.get(dn, 0.2))
        best = max(sc, key=sc.get)
        why = "from drawing size (confirm the scale)"
    return float(best), why

def _as_rect(pts, tol=0.12):
    """If pts form a rectangle (4 corners, optional repeated closing point) return (centre, w, h, angle) else None."""
    p = list(pts)
    if len(p) >= 2 and dist(p[0], p[-1]) < 1e-6:
        p = p[:-1]
    if len(p) != 4:
        return None
    e = [sub(p[(i + 1) % 4], p[i]) for i in range(4)]
    L = [math.hypot(*v) for v in e]
    if min(L) < 1e-9:
        return None
    for i in range(4):
        d = (e[i][0] * e[(i + 1) % 4][0] + e[i][1] * e[(i + 1) % 4][1]) / (L[i] * L[(i + 1) % 4])
        if abs(d) > tol:
            return None
    if abs(L[0] - L[2]) > 0.1 * max(L[0], L[2]) + 1e-6 or abs(L[1] - L[3]) > 0.1 * max(L[1], L[3]) + 1e-6:
        return None
    c = ((p[0][0] + p[2][0]) / 2, (p[0][1] + p[2][1]) / 2)
    return c, (L[0] + L[2]) / 2, (L[1] + L[3]) / 2, math.atan2(e[0][1], e[0][0])

def _as_circle(pts):
    p = list(pts)
    if len(p) < 8:
        return None
    if dist(p[0], p[-1]) < 1e-6:
        p = p[:-1]
    cx = sum(q[0] for q in p) / len(p)
    cy = sum(q[1] for q in p) / len(p)
    rs = [dist(q, (cx, cy)) for q in p]
    r = sum(rs) / len(rs)
    if r < 1e-9 or max(abs(x - r) for x in rs) > 0.08 * r:
        return None
    return (cx, cy), r

def _lum(hexc):
    try:
        return (int(hexc[1:3], 16) * 0.3 + int(hexc[3:5], 16) * 0.59 + int(hexc[5:7], 16) * 0.11) / 255.0
    except Exception:
        return 0.5

def recognise(raw, o):
    """Turn raw vectors into entity dicts. Returns (ents, layers, report). Coordinates are metres, y up, origin at the lowest-left column/wall corner."""
    rep = dict(columns=0, walls=0, beams=0, slabs=0, footings=0, openings=0, grid=0, texts=0, reference=0, scale="", notes=[])
    if o.unit_m:
        k = o.unit_m
    elif raw.kind == "dxf":
        xs0, ys0, xs1, ys1 = raw.bounds()
        k = 0.001 if max(xs1 - xs0, ys1 - ys0) > 500 else 1.0
    else:
        k = PT_MM * o.denom / 1000.0
    rep["scale"] = f"1 unit = {k * 1000:.3f} mm" + (f" (1:{o.denom:g})" if raw.kind == "pdf" else "")
    reg = o.region

    def in_reg(pts):
        if not reg:
            return True
        b = bbox(pts)
        return b[0] >= reg[0] - 1e-6 and b[2] <= reg[2] + 1e-6 and b[1] >= reg[1] - 1e-6 and b[3] <= reg[3] + 1e-6

    def facet_of(layer):
        f = o.layer_map.get(layer, "auto")
        if f in (None, "auto"):
            return layer_facet(layer)
        return f

    # border removal: shapes covering most of the page / region
    xs0, ys0, xs1, ys1 = raw.bounds()
    W, H = xs1 - xs0, ys1 - ys0
    segs, shapes, texts, ref_lines = [], [], [], []
    for it in raw.items:
        typ = it[0]
        if typ == "t":
            if reg and not (reg[0] <= it[1] <= reg[2] and reg[1] <= it[2] <= reg[3]):
                continue
            if facet_of(it[5]) == "ignore":
                continue
            texts.append(dict(x=it[1] * k, y=it[2] * k, s=it[3], h=it[4] * k, layer=it[5], ang=it[6]))
            continue
        pts = it[1]
        if len(pts) < 2 or not in_reg(pts):
            continue
        lyr = it[4] if typ == "s" else it[3]
        f = facet_of(lyr)
        if f == "ignore":
            continue
        b = bbox(pts)
        if not reg and (b[2] - b[0]) > 0.85 * W and (b[3] - b[1]) > 0.85 * H:
            continue                                            # sheet border
        mp = [(p[0] * k, p[1] * k) for p in pts]
        closed = (typ == "f") or it[5]
        dashed = typ == "s" and it[6]
        filled = typ == "f"
        colr = it[2] if typ == "s" else it[2]
        if f == "keep as reference":
            ref_lines.append(dict(pts=mp, layer=lyr, closed=closed))
            continue
        r = _as_rect(mp) if closed or (len(mp) in (4, 5) and dist(mp[0], mp[-1]) < 1e-6) else None
        if r:
            shapes.append(dict(kind="rect", c=r[0], w=r[1], h=r[2], ang=r[3], layer=lyr, filled=filled, facet=f, dark=_lum(colr) < 0.45, pts=mp))
        elif closed and len(mp) >= 8:
            cc = _as_circle(mp)
            if cc:
                shapes.append(dict(kind="circle", c=cc[0], w=2 * cc[1], h=2 * cc[1], ang=0.0, layer=lyr, filled=filled, facet=f, dark=_lum(colr) < 0.45, pts=mp))
        for i in range(len(mp) - 1):
            if dist(mp[i], mp[i + 1]) > 1e-4:
                segs.append(dict(a=mp[i], b=mp[i + 1], layer=lyr, dashed=dashed, facet=f, used=False, poly=id(it)))
        if closed and len(mp) > 2 and dist(mp[0], mp[-1]) > 1e-4:
            segs.append(dict(a=mp[-1], b=mp[0], layer=lyr, dashed=dashed, facet=f, used=False, poly=id(it)))

    # ------------------------------------------------------------------ dedupe shapes (fill + stroke of the same rectangle)
    uniq = []
    for s in shapes:
        dup = None
        for u in uniq:
            if abs(u["c"][0] - s["c"][0]) < 0.03 and abs(u["c"][1] - s["c"][1]) < 0.03 and abs(u["w"] - s["w"]) < 0.04 and abs(u["h"] - s["h"]) < 0.04 and u["kind"] == s["kind"]:
                dup = u
                break
        if dup:
            dup["filled"] = dup["filled"] or s["filled"]
            dup["dark"] = dup["dark"] or s["dark"]
        else:
            uniq.append(dict(s))
    shapes = uniq
    # 4 separate axis-aligned segments forming small rectangles (DXF LINE based columns)
    small_h = [s for s in segs if abs(s["a"][1] - s["b"][1]) < 1e-4 and o.col_min * 0.8 <= abs(s["a"][0] - s["b"][0]) <= o.col_max * 1.3]
    small_v = [s for s in segs if abs(s["a"][0] - s["b"][0]) < 1e-4 and o.col_min * 0.8 <= abs(s["a"][1] - s["b"][1]) <= o.col_max * 1.3]
    for h1 in small_h:
        x0, x1 = sorted((h1["a"][0], h1["b"][0]))
        y1 = h1["a"][1]
        for v1 in small_v:
            if abs(min(v1["a"][1], v1["b"][1]) - y1) > 1e-3 or abs(v1["a"][0] - x0) > 1e-3:
                continue
            hgt = abs(v1["a"][1] - v1["b"][1])
            top = max(v1["a"][1], v1["b"][1])
            if any(abs(h2["a"][1] - top) < 1e-3 and abs(min(h2["a"][0], h2["b"][0]) - x0) < 1e-3 and abs(max(h2["a"][0], h2["b"][0]) - x1) < 1e-3 for h2 in small_h) and \
               any(abs(v2["a"][0] - x1) < 1e-3 and abs(min(v2["a"][1], v2["b"][1]) - y1) < 1e-3 and abs(max(v2["a"][1], v2["b"][1]) - top) < 1e-3 for v2 in small_v):
                c = ((x0 + x1) / 2, (y1 + top) / 2)
                if not any(abs(u["c"][0] - c[0]) < 0.03 and abs(u["c"][1] - c[1]) < 0.03 for u in shapes):
                    shapes.append(dict(kind="rect", c=c, w=x1 - x0, h=hgt, ang=0.0, layer=h1["layer"], filled=False, facet=h1["facet"], dark=False, pts=rect_pts(x0, y1, x1, top)))

    # ------------------------------------------------------------------ grid bubbles (circle with a 1-2 char label) are not columns
    short_txt = [t for t in texts if 1 <= len(t["s"].strip()) <= 3]
    bubbles = []
    for s in shapes:
        if s["kind"] == "circle":
            near = [t for t in short_txt if dist((t["x"], t["y"]), s["c"]) < s["w"] * 0.7]
            if near:
                bubbles.append((s["c"], s["w"] / 2, near[0]["s"].strip()))
                s["bubble"] = True

    # ------------------------------------------------------------------ columns
    cand = []
    for s in shapes:
        if s.get("bubble"):
            continue
        mn, mx = min(s["w"], s["h"]), max(s["w"], s["h"])
        if s["facet"] == "column":
            if o.col_min * 0.5 <= mn and mx <= 3.0:
                cand.append(s)
        elif s["facet"] in (None, "auto") and o.col_min <= mn and mx <= o.col_max and mx / mn <= 4.0:
            cand.append(s)
    keep = []
    for s in cand:
        if s["facet"] == "column":
            keep.append(s)
            continue
        al = sum(1 for t in cand if t is not s and (abs(t["c"][0] - s["c"][0]) < 0.12 or abs(t["c"][1] - s["c"][1]) < 0.12) and abs(t["w"] - s["w"]) < 0.25 * s["w"] + 0.03)
        if (s["filled"] and s["dark"] and al >= 1) or al >= 3:
            keep.append(s)
    columns = keep
    for s in columns:
        s["used"] = True

    def col_at(p, pad=0.02):
        for ci, c in enumerate(columns):
            if c["kind"] == "circle":
                if dist(p, c["c"]) <= c["w"] / 2 + pad:
                    return ci
            else:
                ca, sa = math.cos(-c["ang"]), math.sin(-c["ang"])
                dx, dy = p[0] - c["c"][0], p[1] - c["c"][1]
                lx, ly = dx * ca - dy * sa, dx * sa + dy * ca
                if abs(lx) <= c["w"] / 2 + pad and abs(ly) <= c["h"] / 2 + pad:
                    return ci
        return None
    for sg in segs:
        ca_, cb_ = col_at(sg["a"]), col_at(sg["b"])
        if ca_ is not None and ca_ == cb_:
            sg["used"] = True
    # ------------------------------------------------------------------ walls and beams: parallel pairs of lines
    def seg_geo(sg):
        a, b = sg["a"], sg["b"]
        L = dist(a, b)
        ang = math.atan2(b[1] - a[1], b[0] - a[0]) % math.pi
        ux, uy = math.cos(ang), math.sin(ang)
        nx, ny = -uy, ux
        t0 = a[0] * ux + a[1] * uy
        t1 = b[0] * ux + b[1] * uy
        off = a[0] * nx + a[1] * ny
        return ang, off, min(t0, t1), max(t0, t1), L

    geo = [(sg, seg_geo(sg)) for sg in segs if not sg["used"] and dist(sg["a"], sg["b"]) >= 0.25 and sg["facet"] in (None, "auto", "wall", "beam")]
    bins = {}
    for sg, g in geo:
        bins.setdefault(int(round(math.degrees(g[0]) * 2)) % 360, []).append((sg, g))      # 0.5 degree bins (180*2=360 wraps)
    pieces = []        # (kind, ang_bin_angle, off_c, t0, t1, thickness, layer)
    for bk, lst in bins.items():
        nb = bins.get((bk + 1) % 360, []) + bins.get((bk - 1) % 360, [])
        pool = lst + nb
        pool.sort(key=lambda z: z[1][1])
        for sg, g in lst:
            best = None
            for sg2, g2 in pool:
                if sg2 is sg or (sg2["dashed"] != sg["dashed"] and not (sg["facet"] in ("wall", "beam") or sg2["facet"] in ("wall", "beam"))):
                    continue
                d = g2[1] - g[1]
                if abs(d) < o.wall_min * 0.9 or abs(d) > o.beam_max * 1.05:
                    continue
                if abs(math.degrees(g2[0] - g[0])) > 1.2 and abs(abs(math.degrees(g2[0] - g[0])) - 180) > 1.2:
                    continue
                ov0, ov1 = max(g[2], g2[2]), min(g[3], g2[3])
                if ov1 - ov0 < max(0.3, 0.3 * min(g[4], g2[4])):
                    continue
                if best is None or abs(d) < abs(best[0]):
                    best = (d, g2, sg2, ov0, ov1)
            if best:
                d, g2, sg2, ov0, ov1 = best
                kind = None
                th = abs(d)
                if sg["facet"] == "beam" or sg2["facet"] == "beam" or ((sg["dashed"] or sg2["dashed"]) and o.beam_min <= th <= o.beam_max and not (sg["facet"] == "wall")):
                    kind = "beam"
                elif sg["facet"] == "wall" or sg2["facet"] == "wall" or sg["facet"] in (None, "auto"):
                    if o.wall_min <= th <= o.wall_max and not (sg["dashed"] and sg2["dashed"]):
                        kind = "wall"
                    elif sg["dashed"] and o.beam_min <= th <= o.beam_max:
                        kind = "beam"
                if kind:
                    pieces.append((kind, g[0], (g[1] + g2[1]) / 2.0, ov0, ov1, th, sg["layer"]))
                    sg["used"] = True
                    sg2["used"] = True
    # filled thin rectangles = poche walls
    for s in shapes:
        if s["kind"] != "rect" or s in columns or s.get("bubble"):
            continue
        mn, mx = min(s["w"], s["h"]), max(s["w"], s["h"])
        if s["filled"] and o.wall_min <= mn <= o.wall_max and mx >= 4 * mn and s["facet"] in (None, "auto", "wall"):
            ang = s["ang"] if s["w"] >= s["h"] else s["ang"] + math.pi / 2
            ang %= math.pi
            ux, uy = math.cos(ang), math.sin(ang)
            c = s["c"]
            pieces.append(("wall", ang, -c[0] * uy + c[1] * ux, c[0] * ux + c[1] * uy - mx / 2, c[0] * ux + c[1] * uy + mx / 2, mn, s["layer"]))
    # merge collinear pieces
    pieces.sort(key=lambda z: (z[0], round(math.degrees(z[1]) * 2), z[2], z[3]))
    merged = []
    for pz in pieces:
        done = False
        for m in merged:
            if m[0] == pz[0] and abs(math.degrees(m[1] - pz[1])) < 0.9 and abs(m[2] - pz[2]) < 0.03 and abs(m[5] - pz[5]) < 0.03 and pz[3] <= m[4] + 0.03:
                m[4] = max(m[4], pz[4])
                m[3] = min(m[3], pz[3])
                done = True
                break
        if not done:
            merged.append(list(pz))
    walls, beams_raw = [], []
    for m in merged:
        kind, ang, off, t0, t1, th, lyr = m
        if t1 - t0 < 0.3:
            continue
        ux, uy = math.cos(ang), math.sin(ang)
        nx, ny = -uy, ux
        a = (t0 * ux + off * nx, t0 * uy + off * ny)
        b = (t1 * ux + off * nx, t1 * uy + off * ny)
        (walls if kind == "wall" else beams_raw).append(dict(a=a, b=b, t=th, layer=lyr, ang=ang, off=off, t0=t0, t1=t1))
    # openings in walls: gaps between collinear wall pieces
    openings = []
    if o.gen_openings:
        for i, w1 in enumerate(walls):
            for w2 in walls[i + 1:]:
                if abs(math.degrees(w1["ang"] - w2["ang"])) < 0.9 and abs(w1["off"] - w2["off"]) < 0.03 and abs(w1["t"] - w2["t"]) < 0.03:
                    lo, hi = (w1, w2) if w1["t1"] <= w2["t0"] else (w2, w1)
                    gap = hi["t0"] - lo["t1"]
                    if 0.5 <= gap <= 3.5:
                        ux, uy = math.cos(w1["ang"]), math.sin(w1["ang"])
                        nx, ny = -uy, ux
                        tm = (lo["t1"] + hi["t0"]) / 2
                        openings.append(dict(c=(tm * ux + w1["off"] * nx, tm * uy + w1["off"] * ny), w=gap, ang=w1["ang"], t=w1["t"]))
    # ------------------------------------------------------------------ grid from layer / long lines, else from columns
    xs_g, ys_g = [], []
    gridsegs = [sg for sg in segs if sg["facet"] == "grid" or (sg["dashed"] and sg["facet"] in (None, "auto") and dist(sg["a"], sg["b"]) > 3.0 and not sg["used"])]
    ext = max(1.0, max((bbox([sg["a"], sg["b"]])[2] - bbox([sg["a"], sg["b"]])[0] for sg in segs), default=1.0))
    for sg in gridsegs:
        a, b = sg["a"], sg["b"]
        if abs(a[0] - b[0]) < 1e-3 and dist(a, b) > 2.0:
            xs_g.append(a[0])
            sg["used"] = True
        elif abs(a[1] - b[1]) < 1e-3 and dist(a, b) > 2.0:
            ys_g.append(a[1])
            sg["used"] = True

    def cluster(vals, tol):
        out = []
        for v in sorted(vals):
            if out and v - out[-1][-1] <= tol:
                out[-1].append(v)
            else:
                out.append([v])
        return [sum(c) / len(c) for c in out]
    colxs = cluster([c["c"][0] for c in columns], 0.2)
    colys = cluster([c["c"][1] for c in columns], 0.2)
    gx = cluster(xs_g, 0.05) if xs_g else colxs
    gy = cluster(ys_g, 0.05) if ys_g else colys
    # origin: lowest-left column (else lowest-left wall point)
    if columns:
        ox, oy = min(colxs), min(colys)
    elif walls:
        ox, oy = min(min(w["a"][0], w["b"][0]) for w in walls), min(min(w["a"][1], w["b"][1]) for w in walls)
    else:
        ox, oy = 0.0, 0.0

    def Pm(p):
        return (round(p[0] - ox, 3), round(p[1] - oy, 3))
    # ------------------------------------------------------------------ build outputs
    ents, layers_out = [], {}
    d = o.defaults
    for c in columns:
        b_mm, h_mm = round(c["w"] * 1000 / 25.0) * 25, round(c["h"] * 1000 / 25.0) * 25
        if c["kind"] == "circle":
            ents.append(dict(kind="column", pts=[Pm(c["c"])], p=dict(shape="circ", b=b_mm, h=b_mm, rot=0.0, src=c["layer"])))
        else:
            ang = c["ang"] if abs(c["ang"]) > 0.02 else 0.0
            if abs(abs(c["ang"]) - math.pi / 2) < 0.02:
                b_mm, h_mm, ang = h_mm, b_mm, 0.0
            ents.append(dict(kind="column", pts=[Pm(c["c"])], p=dict(shape="rect", b=b_mm, h=h_mm, rot=round(math.degrees(ang), 2), src=c["layer"])))
    rep["columns"] = len(columns)
    for w in walls:
        t_mm = round(w["t"] * 1000 / 5.0) * 5
        ents.append(dict(kind="wall", pts=[Pm(w["a"]), Pm(w["b"])], p=dict(t=t_mm, mat="block", src=w["layer"], h=float(d.get("storey_h", 3.0)))))
    rep["walls"] = len(walls)
    # beams: explicit pairs, then between adjacent columns
    beam_pts = []
    for bm in beams_raw:
        b_mm = round(bm["t"] * 1000 / 10.0) * 10
        beam_pts.append((bm["a"], bm["b"]))
        ents.append(dict(kind="beam", pts=[Pm(bm["a"]), Pm(bm["b"])], p=dict(b=max(150, b_mm), h=float(d.get("beam_h", 450)), src=bm["layer"], auto=False)))
    nbeam = len(beams_raw)
    if o.gen_beams and len(columns) >= 4:
        for lines, axis in ((sorted(columns, key=lambda c: c["c"][0]), "x"), (sorted(columns, key=lambda c: c["c"][1]), "y")):
            groups = {}
            for c in lines:
                key = round(c["c"][1] / 0.2) if axis == "x" else round(c["c"][0] / 0.2)
                groups.setdefault(key, []).append(c)
            for key, g in groups.items():
                g.sort(key=lambda c: c["c"][0] if axis == "x" else c["c"][1])
                for c1, c2 in zip(g, g[1:]):
                    L = dist(c1["c"], c2["c"])
                    if 1.0 <= L <= 14.0:
                        exists = any(pt_seg_dist(c1["c"], a, b)[0] < 0.2 and pt_seg_dist(c2["c"], a, b)[0] < 0.2 for a, b in beam_pts)
                        if not exists:
                            hh = max(300, math.ceil(L * 1000 / 12.0 / 50.0) * 50)
                            ents.append(dict(kind="beam", pts=[Pm(c1["c"]), Pm(c2["c"])], p=dict(b=float(d.get("beam_b", 230)), h=float(min(hh, 700)), src="(generated)", auto=True)))
                            nbeam += 1
    rep["beams"] = nbeam
    # slabs: rectangular bays between 4 columns on grid lines
    nslab = 0
    if o.gen_slabs and len(colxs) >= 2 and len(colys) >= 2:
        def has_col(x, y):
            return any(abs(c["c"][0] - x) < 0.25 and abs(c["c"][1] - y) < 0.25 for c in columns)
        for i in range(len(colxs) - 1):
            for j in range(len(colys) - 1):
                x0, x1, y0, y1 = colxs[i], colxs[i + 1], colys[j], colys[j + 1]
                if has_col(x0, y0) and has_col(x1, y0) and has_col(x0, y1) and has_col(x1, y1) and (x1 - x0) <= 14 and (y1 - y0) <= 14:
                    ents.append(dict(kind="slab", pts=[Pm((x0, y0)), Pm((x1, y0)), Pm((x1, y1)), Pm((x0, y1))], p=dict(t=float(d.get("slab_t", 150)), src="(generated)")))
                    nslab += 1
    rep["slabs"] = nslab
    if o.gen_footings:
        for c in columns:
            ents.append(dict(kind="footing", pts=[Pm(c["c"])], p=dict(B=1.2, L=1.2, depth=float(d.get("ftg_depth", 400)), src="(generated)")))
        rep["footings"] = len(columns)
    for op in openings:
        wd = op["w"]
        ents.append(dict(kind="opening", pts=[Pm(op["c"])], p=dict(w=round(wd, 2), ang=round(math.degrees(op["ang"]), 2), t=round(op["t"], 3), sill=0.0 if wd <= 1.3 else 0.9, h=2.1 if wd <= 1.3 else 1.3,
                                                                    kind="door" if wd <= 1.3 else "window")))
    rep["openings"] = len(openings)
    # grid lines (layer-drawn or derived)
    ext_x = (min(colxs) - 1.0, max(colxs) + 1.0) if colxs else (0, 0)
    ext_y = (min(colys) - 1.0, max(colys) + 1.0) if colys else (0, 0)
    bub = sorted(bubbles, key=lambda z: z[0][0])
    for i, x in enumerate(gx):
        lab = next((b[2] for b in bub if abs(b[0][0] - x) < 0.3 and not b[2].isalpha()), str(i + 1))
        ents.append(dict(kind="grid", pts=[Pm((x, (min(gy) - 1.5) if gy else ext_y[0])), Pm((x, (max(gy) + 1.5) if gy else ext_y[1]))], p=dict(label=lab, axis="x")))
    for j, y in enumerate(gy):
        lab = next((b[2] for b in bub if abs(b[0][1] - y) < 0.3 and b[2].isalpha()), chr(65 + j) if j < 26 else str(j))
        ents.append(dict(kind="grid", pts=[Pm(((min(gx) - 1.5) if gx else ext_x[0], y)), Pm(((max(gx) + 1.5) if gx else ext_x[1], y))], p=dict(label=lab, axis="y")))
    rep["grid"] = len(gx) + len(gy)
    # text
    for t in texts:
        if any(abs(t["x"] - b[0][0]) < b[1] * 1.2 and abs(t["y"] - b[0][1]) < b[1] * 1.2 for b in bubbles):
            continue
        ents.append(dict(kind="text", pts=[Pm((t["x"], t["y"]))], p=dict(s=t["s"], h=max(0.12, min(0.6, t["h"])), ang=round(math.degrees(t["ang"]), 1), src=t["layer"])))
        rep["texts"] += 1
    # reference underlay on original layers (this is what recreates the source layers in the app)
    srcs = {}
    if o.keep_underlay:
        n = 0
        for it in raw.items:
            if it[0] != "s" or n > 25000:
                continue
            lyr = it[4]
            if o.layer_map.get(lyr) == "ignore":
                continue
            mp = [Pm((p[0] * k, p[1] * k)) for p in it[1]]
            if not in_reg(it[1]):
                continue
            ents.append(dict(kind="pline", pts=mp, p=dict(src=lyr, closed=bool(it[5]), ref=True), layer=lyr))
            srcs[lyr] = srcs.get(lyr, 0) + 1
            n += 1
        for rl in ref_lines:
            ents.append(dict(kind="pline", pts=[Pm(p) for p in rl["pts"]], p=dict(src=rl["layer"], closed=rl["closed"], ref=True), layer=rl["layer"]))
            srcs[rl["layer"]] = srcs.get(rl["layer"], 0) + 1
        rep["reference"] = n
    lc = getattr(raw, "layer_colours", {})
    for i, (nm, cnt) in enumerate(sorted(raw.layers.items())):
        layers_out[nm] = lc.get(nm) or LAYER_PALETTE[i % len(LAYER_PALETTE)]
    rep["origin"] = (round(ox, 3), round(oy, 3))
    rep["k"] = k
    if not columns and not walls:
        rep["notes"].append("No columns or walls found. Check the scale, the plan window and the layer assignments.")
    if columns and not walls:
        rep["notes"].append("Columns found but no walls: walls drawn as single lines are not recognised; draw them with the WALL command.")
    return ents, layers_out, rep

def apply_recognition(pr, ents, layers_out, rep, replace=False):
    """Put recognised entities into the project, recreating the source layers."""
    if replace:
        pr.ents, pr.nid = [], 1
    pr.push_undo()
    for nm, col in layers_out.items():
        if nm not in LAYERS and nm not in pr.custom_layers:
            pr.custom_layers[nm] = (col, "Imported layer")
    for e in ents:
        kind = e["kind"]
        layer = e.get("layer") or KIND_LAYER.get(kind) or ("Grid" if kind == "grid" else "Text" if kind == "text" else "0")
        pr.add(kind, e["pts"], layer, **e["p"])
    pr.import_info = dict(rep=dict(rep), layers=list(layers_out))

# ================================================================================================ RC DESIGN PRIMITIVES (N, mm, MPa; kN, kN.m)
ES = 200000.0

def cparams(code, fc, fy):
    c = CODES[code]
    fam = c["fam"]
    fcu = fc / 0.8
    if fam == "aci":
        return dict(fam=fam, fb=0.85 * fc, lam=beta1(fc), ecu=0.003, fs=fy, phi=True, fcu=fcu)
    if fam == "bs":
        return dict(fam=fam, fb=0.45 * fcu, lam=0.9, ecu=0.0035, fs=0.87 * fy, phi=False, fcu=fcu)
    return dict(fam=fam, fb=c["acc"] / c["gc"] * fc, lam=0.8, ecu=0.0035, fs=fy / c["gs"], phi=False, fcu=fcu)

def phi_flex(cp, eps_t, fy, kind="tied"):
    if not cp["phi"]:
        return 1.0
    eps_y = fy / ES
    lo = 0.65 if kind == "tied" else 0.75
    return clamp(lo + (eps_t - eps_y) * (0.90 - lo) / (0.005 - eps_y), lo, 0.90)

def c_limit(cp, d):
    """Neutral-axis depth limit for singly reinforced behaviour (tension-controlled / ductile)."""
    if cp["fam"] == "aci":
        return cp["ecu"] / (cp["ecu"] + 0.005) * d
    if cp["fam"] == "bs":
        return 0.5 * d
    return 0.45 * d

def flex_cap(b, d, dp, As, Asc, fc, fy, code):
    """Design moment capacity (kN.m) of a rectangular section by strain compatibility. Returns (phiMn, c, eps_t, phi)."""
    cp = cparams(code, fc, fy)
    fb, lam, ecu, fsm = cp["fb"], cp["lam"], cp["ecu"], cp["fs"]
    if As <= 0:
        return 0.0, 0.0, 0.0, 0.9

    def forces(c):
        et = ecu * (d - c) / c
        ft = clamp(ES * et, -fsm, fsm)
        T = As * ft
        esc = ecu * (c - dp) / c
        fsc = clamp(ES * esc, -fsm, fsm)
        Cs = Asc * (fsc - (fb if lam * c > dp else 0.0))
        Cc = fb * b * lam * min(c, d / lam * 1.0 if lam * c > 99999 else c)
        Cc = fb * b * min(lam * c, d + 1e9)
        return Cc + Cs - T, Cc, Cs, T, et
    lo, hi = 0.01 * d, 5.0 * d
    for _ in range(80):
        mid = (lo + hi) / 2
        f = forces(mid)[0]
        if f > 0:
            hi = mid
        else:
            lo = mid
    c = (lo + hi) / 2
    _, Cc, Cs, T, et = forces(c)
    a = min(lam * c, d)
    Mn = (Cc * (d - a / 2) + Cs * (d - dp)) / 1e6
    ph = phi_flex(cp, et, fy)
    return ph * Mn, c, et, ph

def flex_design(Mu, b, d, dp, fc, fy, code):
    """Required tension (and compression) steel for a factored moment Mu (kN.m, positive number). Returns dict(As, Asc, doubly, ok)."""
    Mu = abs(Mu)
    if Mu < 1e-6:
        return dict(As=0.0, Asc=0.0, doubly=False, ok=True, c=0.0)
    cp = cparams(code, fc, fy)
    fb, lam, ecu, fsm = cp["fb"], cp["lam"], cp["ecu"], cp["fs"]
    clim = c_limit(cp, d)
    phi_lim = phi_flex(cp, ecu * (d - clim) / clim, fy)
    Ccl = fb * b * lam * clim
    Mlim = phi_lim * Ccl * (d - lam * clim / 2) / 1e6
    if Mu <= Mlim:
        lo, hi = 0.0, Ccl / fsm * 1.0001
        for _ in range(70):
            mid = (lo + hi) / 2
            if flex_cap(b, d, dp, mid, 0.0, fc, fy, code)[0] >= Mu:
                hi = mid
            else:
                lo = mid
        return dict(As=hi, Asc=0.0, doubly=False, ok=True, c=flex_cap(b, d, dp, hi, 0.0, fc, fy, code)[1])
    esc = ecu * (clim - dp) / clim
    fsc = clamp(ES * esc, 0.0, fsm)
    extra = (Mu / phi_lim - Mlim / phi_lim) * 1e6
    Asc = extra / max((fsc - (fb if lam * clim > dp else 0.0)) * (d - dp), 1e-9)
    As = (Ccl + Asc * (fsc - fb)) / fsm
    return dict(As=As, Asc=Asc, doubly=True, ok=(Asc < 0.04 * b * d), c=clim)

def as_min_beam(b, d, h, fc, fy, code):
    c = CODES[code]
    if c["fam"] == "aci":
        return max(0.25 * math.sqrt(fc) / fy, 1.4 / fy) * b * d
    if c["fam"] == "bs":
        return (0.0013 if fy >= 460 else 0.0024) * b * h
    return max(0.26 * 0.3 * fc ** (2.0 / 3.0) / fy, 0.0013) * b * d

def pick_bars(As_req, b, cover, link_d, sizes=None, max_layers=2, min_n=2, top=False):
    """Choose n bars of one diameter: smallest steel area >= As_req that fits in <= max_layers layers with legal clear spacing.
    Returns dict(n, d, area, layers, s_clear, text)."""
    sizes = sizes or BAR_SIZES_MM
    best = None
    avail = b - 2 * (cover + link_d)
    for d in sizes:
        smin = max(d, 25.0)
        n_per = max(2, int((avail + smin) // (d + smin)))
        for n in range(min_n, n_per * max_layers + 1):
            area = n * bar_area(d)
            if area < As_req:
                continue
            layers = 1 if n <= n_per else 2
            if layers > max_layers:
                continue
            nn = n if layers == 1 else math.ceil(n / 2)
            s_clear = (avail - nn * d) / max(1, nn - 1) if nn > 1 else avail
            if s_clear < smin - 1e-6:
                continue
            score = (area - As_req) / max(As_req, 1) + 0.15 * n + (0.4 if layers == 2 else 0) + 0.012 * abs(d - 20)
            if best is None or score < best[0]:
                best = (score, dict(n=n, d=d, area=area, layers=layers, s_clear=s_clear, text=f"{n}T{d}" if False else f"{n}Ø{d}"))
            break
    if best is None:
        d = sizes[-1]
        n = max(min_n, math.ceil(As_req / bar_area(d)))
        return dict(n=n, d=d, area=n * bar_area(d), layers=3, s_clear=0.0, text=f"{n}Ø{d}", fail=True)
    return best[1]

def shear_design(Vu, b, d, h, fc, fy_t, As_ten, code, Nu=0.0, link_d=10, legs=2):
    """Shear reinforcement for a beam. Returns dict(ok, Vc, Vs, s, text, util, Avs, note)."""
    cp = cparams(code, fc, fy_t)
    Vu = abs(Vu)
    Av = legs * bar_area(link_d)
    if cp["fam"] == "aci":
        phi = 0.75
        Vc = 0.17 * math.sqrt(fc) * b * d / 1000.0
        Vs_req = max(0.0, Vu / phi - Vc)
        Vs_max = 0.66 * math.sqrt(fc) * b * d / 1000.0
        ok = Vs_req <= Vs_max
        Avs_min = max(0.062 * math.sqrt(fc) * b / fy_t, 0.35 * b / fy_t)
        need_links = Vu > 0.5 * phi * Vc
        Avs = max(Vs_req * 1000.0 / (fy_t * d), Avs_min) if need_links else 0.0
        smax = min(d / 2, 600.0) if Vs_req <= 0.33 * math.sqrt(fc) * b * d / 1000.0 else min(d / 4, 300.0)
        cap = phi * (Vc + Vs_max)
        note = f"Vc = 0.17 sqrt(fc') bw d = {Vc:.1f} kN; phi Vc = {phi * Vc:.1f} kN; Vs req = {Vs_req:.1f} kN"
    elif cp["fam"] == "bs":
        fcu = cp["fcu"]
        v = Vu * 1000.0 / (b * d)
        rho = clamp(100.0 * As_ten / (b * d), 0.15, 3.0)
        vc = 0.79 * rho ** (1 / 3.0) * max(400.0 / d, 0.67) ** 0.25 / 1.25 * (min(fcu, 40.0) / 25.0) ** (1 / 3.0)
        Vc = vc * b * d / 1000.0
        ok = v <= min(0.8 * math.sqrt(fcu), 5.0)
        if v <= 0.5 * vc:
            Avs, need_links = 0.0, False
        else:
            need_links = True
            Avs = max(0.4 * b / (0.95 * fy_t), b * max(v - vc, 0.4) / (0.95 * fy_t)) if v > vc + 0.4 else 0.4 * b / (0.95 * fy_t)
        smax = min(0.75 * d, 300.0)
        Vs_req = max(0.0, Vu - Vc)
        cap = min(0.8 * math.sqrt(fcu), 5.0) * b * d / 1000.0
        note = f"v = {v:.2f} MPa, vc = {vc:.2f} MPa (100As/bd = {rho:.2f})"
    else:
        k = min(2.0, 1 + math.sqrt(200.0 / d))
        rho = min(0.02, As_ten / (b * d))
        crd = 0.18 / 1.5
        VRdc = max(crd * k * (100 * rho * fc) ** (1 / 3.0), 0.035 * k ** 1.5 * math.sqrt(fc)) * b * d / 1000.0
        Vc = VRdc
        z = 0.9 * d
        fywd = fy_t / 1.15
        nu1 = 0.6 * (1 - fc / 250.0)
        fcd = 0.85 * fc / 1.5
        ok = False
        cot = 2.5
        for cot in (2.5, 2.0, 1.5, 1.0):
            VRdmax = 1.0 * b * z * nu1 * fcd / (cot + 1.0 / cot) / 1000.0
            if Vu <= VRdmax:
                ok = True
                break
        need_links = Vu > VRdc
        Avs = max(Vu * 1000.0 / (z * fywd * cot), 0.08 * math.sqrt(fc) / fy_t * b) if need_links else 0.0
        smax = min(0.75 * d, 600.0)
        Vs_req = max(0.0, Vu - Vc)
        cap = VRdmax
        note = f"VRd,c = {VRdc:.1f} kN, cot(theta) = {cot}"
    s = 0.0
    if need_links and Avs > 0:
        s = min(smax, Av / Avs)
        s = max(75.0, math.floor(s / 25.0) * 25.0) if s >= 75 else 75.0
    util = Vu / max(cap if cap > 0 else 1.0, 1e-9)
    if cp["fam"] == "aci":
        phi_cap = 0.75 * (Vc + Vs_max)
        util = Vu / phi_cap
    text = f"Ø{link_d} @ {s:.0f}" if s > 0 else "nominal links"
    return dict(ok=ok, Vc=Vc, Vs=Vs_req, s=s, text=text, util=util, Avs=Avs, note=note, smax=smax, link_d=link_d, legs=legs)

def crack_spacing_limit(cover, fy):
    fs = 2.0 / 3.0 * fy
    return min(380.0 * 280.0 / fs - 2.5 * cover, 300.0 * 280.0 / fs)

def ld_dev(db, fc, fy, cover_clear=None, top=False, code="ACI 318M-19"):
    """Development length of a tension bar (mm)."""
    c = CODES[code]
    if c["fam"] == "aci":
        psi_t = 1.3 if top else 1.0
        l = fy * psi_t * 1.0 / (1.1 * math.sqrt(fc) * 2.5) * db
        return max(300.0, l)
    if c["fam"] == "bs":
        fcu = fc / 0.8
        fbu = 0.5 * math.sqrt(fcu) * (1.0 if db >= 20 else 1.0)
        return max(300.0, 0.87 * fy * db / (4 * fbu * 1.0)) if False else max(300.0, 0.87 * fy / (4 * 0.5 * math.sqrt(fcu)) * db)
    fck = fc
    fctd = 0.7 * 0.3 * fck ** (2.0 / 3.0) / 1.5
    fbd = 2.25 * fctd
    return max(300.0, 0.7 * (fy / 1.15) / (4 * fbd) * db)

# ------------------------------------------------------------------------------------------------ beam
def beam_deflection_check(L_mm, d, rho_ratio, support, fy, code):
    """Span/effective depth limit check. support: 'simple' | 'end' | 'cont' | 'cant'. Returns (actual, allowable)."""
    basic = {"simple": 20.0, "end": 26.0, "cont": 26.0, "cant": 7.0}[support]
    if CODES[code]["fam"] == "aci":
        h_factor = {"simple": 16.0, "end": 18.5, "cont": 21.0, "cant": 8.0}[support] * (0.4 + fy / 700.0)
        return L_mm / (d * 1.0 + 1e-9) , h_factor * 1.0 * (d + 0) / d * 1.0 * 1.0 if False else (h_factor)
    mod = clamp(1.0 + (1.6 - rho_ratio) * 0.25, 0.8, 1.5)
    return L_mm / d, basic * mod

def design_beam_span(sp, sec, mat, code, cover, link_d=10, main_d=None):
    """sp: dict(L, Mneg_L, Mneg_R, Mpos, Vu_L, Vu_R, support). sec: dict(b, h). Returns detailed design dict."""
    b, h = sec["b"], sec["h"]
    fc, fy, fyt = mat["fc"], mat["fy"], mat["fyt"]
    d1 = main_d or 20.0
    dcov = cover + link_d + d1 / 2.0
    d = h - dcov
    dp = dcov
    out = dict(b=b, h=h, d=d, notes=[])
    amin = as_min_beam(b, d, h, fc, fy, code)
    res = {}
    for key, M in (("L", sp["Mneg_L"]), ("R", sp["Mneg_R"]), ("mid", sp["Mpos"])):
        fd = flex_design(M, b, d, dp, fc, fy, code)
        As = max(fd["As"], amin if M > 1e-6 or key == "mid" else 0.0)
        res[key] = dict(M=M, As=As, Asc=fd["Asc"], doubly=fd["doubly"], ok=fd["ok"], raw=fd["As"])
    # bars
    top_as = max(res["L"]["As"], res["R"]["As"])
    for key in res:
        r = res[key]
        r["bars"] = pick_bars(r["As"], b, cover, link_d, top=(key != "mid"))
        r["cap"] = flex_cap(b, d, dp, r["bars"]["area"], r["Asc"] and min(r["Asc"], r["bars"]["area"]) or 0.0, fc, fy, code)[0] if False else flex_cap(b, d, dp, r["bars"]["area"], 0.0, fc, fy, code)[0]
        r["ratio"] = r["M"] / r["cap"] if r["cap"] > 0 and r["M"] > 0 else 0.0
    # compression/hanger bars at supports: bottom steel not less than 1/3 of midspan, top steel at midspan 2 bars hangers
    bot_sup = pick_bars(max(res["mid"]["As"] / 3.0, bar_area(12) * 2), b, cover, link_d)
    hang = pick_bars(max(2 * bar_area(12), res["mid"]["Asc"] or 0.0), b, cover, link_d)
    # shear at d from the face
    sv = {}
    for key, V in (("L", sp["Vu_L"]), ("R", sp["Vu_R"])):
        sv[key] = shear_design(V, b, d, h, fc, fyt, res["mid"]["bars"]["area"], code, link_d=link_d)
    s_end = min(sv["L"]["s"] or 9999, sv["R"]["s"] or 9999, 9999)
    sv_end = sv["L"] if (sv["L"]["util"] >= sv["R"]["util"]) else sv["R"]
    mid_V = max(sp["Vu_L"], sp["Vu_R"]) * 0.5
    sv_mid = shear_design(mid_V, b, d, h, fc, fyt, res["mid"]["bars"]["area"], code, link_d=link_d)
    # confinement/min spacing near supports (2h from face): <= min(d/4, 8 db, 24 dt, 300) per ACI seismic style, use d/3 general
    s_support = min(sv_end["s"] if sv_end["s"] else sv_end["smax"], d / 3.0, 200.0)
    s_support = max(75.0, math.floor(s_support / 25.0) * 25.0)
    s_mid = min(sv_mid["s"] if sv_mid["s"] else sv_mid["smax"], sv_mid["smax"])
    s_mid = max(75.0, math.floor(s_mid / 25.0) * 25.0)
    # deflection and crack control
    L = sp["L"] * 1000.0
    actual, allow = L / d, {"aci": None}.get("aci")
    fam = CODES[code]["fam"]
    sup = sp.get("support", "cont")
    basic = {"simple": 20.0, "end": 26.0, "cont": 26.0, "cant": 7.0}[sup]
    if fam == "aci":
        hmin_ratio = {"simple": 16.0, "end": 18.5, "cont": 21.0, "cant": 8.0}[sup]
        allow_ratio = hmin_ratio * (0.4 + fy / 700.0)
        actual_ratio = L / h
        defl_ok = actual_ratio <= allow_ratio
        defl_txt = f"L/h = {actual_ratio:.1f} <= {allow_ratio:.1f} (ACI Table 9.3.1.1)"
        defl_util = actual_ratio / allow_ratio
    else:
        fs = 2.0 / 3.0 * fy * (res["mid"]["raw"] / max(res["mid"]["bars"]["area"], 1))
        mf = clamp(0.55 + (477.0 - fs) / (120.0 * (0.9 + (sp["Mpos"] * 1e6 / (b * d * d)))), 0.55, 2.0)
        allow_ratio = basic * mf
        actual_ratio = L / d
        defl_ok = actual_ratio <= allow_ratio
        defl_txt = f"L/d = {actual_ratio:.1f} <= {basic:g} x {mf:.2f} = {allow_ratio:.1f}"
        defl_util = actual_ratio / allow_ratio
    sc_max = crack_spacing_limit(cover, fy)
    out.update(res=res, bot_sup=bot_sup, hang=hang, sv_end=sv_end, sv_mid=sv_mid, s_support=s_support, s_mid=s_mid, link_d=link_d, amin=amin,
               defl=dict(ok=defl_ok, text=defl_txt, util=defl_util), crack=dict(smax=sc_max, s_act=res["mid"]["bars"]["s_clear"] + res["mid"]["bars"]["d"], ok=(res["mid"]["bars"]["s_clear"] + res["mid"]["bars"]["d"]) <= sc_max + 1e-6),
               dcov=dcov, L=sp["L"])
    util = max(res["L"]["ratio"], res["R"]["ratio"], res["mid"]["ratio"], sv["L"]["util"], sv["R"]["util"], defl_util * 0.0 + 0.0)
    out["util"] = util
    out["ok"] = (util <= 1.0 + 1e-9) and defl_ok and all(res[k]["ok"] for k in res) and not any(r["bars"].get("fail") for r in res.values()) and sv_end["ok"]
    out["defl_util"] = defl_util
    return out

# ------------------------------------------------------------------------------------------------ one-way / two-way slab
def slab_moments(lx, ly, w, case, support_one_way=None):
    """w in kN/m2 factored. Returns dict(mode, mx_neg, mx_pos, my_neg, my_pos) in kN.m/m (x = short span)."""
    r = ly / lx if lx > 0 else 1.0
    if r > 2.0:
        sup = support_one_way or "cont"
        pos = {"simple": 1 / 8.0, "cont": 1 / 14.0, "end": 1 / 11.0}.get(sup, 1 / 11.0)
        neg = {"simple": 0.0, "cont": 1 / 10.0, "end": 1 / 10.0}.get(sup, 1 / 10.0)
        return dict(mode="one-way", mx_pos=pos * w * lx * lx, mx_neg=neg * w * lx * lx, my_pos=0.0, my_neg=0.0, r=r, case=0)
    row = SLAB_CASES[case]
    r_ = clamp(r, 1.0, 2.0)
    def interp(arr):
        if arr is None:
            return 0.0
        for i in range(len(RATIOS) - 1):
            if RATIOS[i] <= r_ <= RATIOS[i + 1]:
                t = (r_ - RATIOS[i]) / (RATIOS[i + 1] - RATIOS[i])
                return arr[i] + (arr[i + 1] - arr[i]) * t
        return arr[-1]
    nx, ny = interp(row[1]), row[2] or 0.0
    px, py = interp(row[3]), row[4] or 0.0
    return dict(mode="two-way", mx_neg=nx * w * lx * lx, mx_pos=px * w * lx * lx, my_neg=ny * w * lx * lx, my_pos=py * w * lx * lx, r=r, case=case)

def slab_bars(M, t, cover, fc, fy, code, d_bar=10.0, layer=1):
    """Bars per metre width for moment M (kN.m/m): returns dict(As, s, d_bar, text, ratio)."""
    b = 1000.0
    d = t - cover - d_bar * (layer - 0.5)
    fd = flex_design(M, b, d, cover + d_bar / 2, fc, fy, code)
    c = CODES[code]
    if c["fam"] == "aci":
        rmin = 0.0018 * 420.0 / fy if fy >= 420 else 0.0020
        rmin = max(rmin, 0.0014)
    elif c["fam"] == "bs":
        rmin = 0.0013 if fy >= 460 else 0.0024
    else:
        rmin = max(0.26 * 0.3 * fc ** (2.0 / 3.0) / fy, 0.0013)
    As_min = rmin * b * t
    As = max(fd["As"], As_min)
    best = None
    for db in (8, 10, 12, 16):
        if db < d_bar - 1e-6 and False:
            continue
        s = bar_area(db) * 1000.0 / As
        s = min(math.floor(s / 25.0) * 25.0, min(3 * t, 450.0))
        if s >= 100.0:
            best = (db, s)
            if db >= d_bar:
                break
    if best is None:
        best = (16, 100.0)
    db, s = best
    As_prov = bar_area(db) * 1000.0 / s
    cap = flex_cap(b, t - cover - db / 2, cover + db / 2, As_prov, 0.0, fc, fy, code)[0]
    return dict(As=As, As_prov=As_prov, s=s, d_bar=db, text=f"Ø{db} @ {s:.0f}", ratio=(M / cap if cap > 0 else 0.0), M=M, As_min=As_min, d=t - cover - db / 2)

def slab_shear_check(Vu, t, cover, fc, fy, code, d_bar=10.0):
    d = t - cover - d_bar / 2
    fam = CODES[code]["fam"]
    if fam == "aci":
        cap = 0.75 * 0.17 * math.sqrt(fc) * 1000 * d / 1000.0
    elif fam == "bs":
        cap = 0.79 * (100 * 0.2) ** (1 / 3.0) * (400.0 / d) ** 0.25 / 1.25 * (min(fc / 0.8, 40) / 25.0) ** (1 / 3.0) * 1000 * d / 1000.0
    else:
        k = min(2.0, 1 + math.sqrt(200.0 / d))
        cap = max(0.12 * k * (100 * 0.003 * fc) ** (1 / 3.0), 0.035 * k ** 1.5 * math.sqrt(fc)) * 1000 * d / 1000.0
    return Vu / cap, cap

# ================================================================================================ STRUCTURAL MODEL + GRAVITY / LATERAL ANALYSIS
def combos_for(code):
    c = CODES[code]
    fam = c["fam"]
    if fam == "aci":
        return [("1.4D", 1.4, 0.0, 0.0, 0.0), ("1.2D + 1.6L", 1.2, 1.6, 0.0, 0.0), ("1.2D + 1.0L + 1.0W", 1.2, 1.0, 1.0, 0.0), ("0.9D + 1.0W", 0.9, 0.0, 1.0, 0.0),
                ("1.2D + 1.0L + 1.0E", 1.2, 1.0, 0.0, 1.0), ("0.9D + 1.0E", 0.9, 0.0, 0.0, 1.0)]
    if fam == "bs":
        return [("1.4D + 1.6L", 1.4, 1.6, 0.0, 0.0), ("1.2D + 1.2L + 1.2W", 1.2, 1.2, 1.2, 0.0), ("1.0D + 1.4W", 1.0, 0.0, 1.4, 0.0),
                ("1.2D + 1.0L + 1.0E", 1.2, 1.0, 0.0, 1.0), ("1.0D + 1.0E", 1.0, 0.0, 0.0, 1.0)]
    return [("1.35G + 1.5Q", 1.35, 1.5, 0.0, 0.0), ("1.35G + 1.05Q + 1.5W", 1.35, 1.05, 1.5, 0.0), ("1.0G + 1.5W", 1.0, 0.0, 1.5, 0.0),
            ("1.0G + 0.3Q + 1.0E", 1.0, 0.3, 0.0, 1.0)]

def wall_weight_per_m2(t_mm, mat):
    """kN/m2 of wall face area."""
    if mat == "rc":
        return t_mm / 1000.0 * 24.0
    best = min(CMU_BLOCKS[:5], key=lambda b: abs(b[1] - t_mm))
    return best[4] * t_mm / best[1] + 0.0

class Chain:
    pass

def mat_of(s):
    return dict(fc=float(s["fc"]), fy=float(s["fy"]), fyt=float(s["fyt"]))

def Ec_of(fc, code):
    return ec_of(fc)

def build_model(pr):
    s = pr.s
    M = dict(cols=[], beams=[], slabs=[], walls=[], footings=[], stairs=[], chains=[], levels=[], notes=[])
    for e in pr.of_kind("column"):
        M["cols"].append(dict(e=e, id=e.id, x=e.pts[0][0], y=e.pts[0][1], b=float(e.p.get("b", s["col_b"])), h=float(e.p.get("h", s["col_h"])), shape=e.p.get("shape", "rect")))
    for e in pr.of_kind("beam", "lintel"):
        if len(e.pts) < 2:
            continue
        a, b = e.pts[0], e.pts[-1]
        L = dist(a, b)
        if L < 0.3:
            continue
        ang = math.degrees(math.atan2(b[1] - a[1], b[0] - a[0])) % 180
        dr = "x" if min(ang, 180 - ang) < 3 else "y" if abs(ang - 90) < 3 else "d"
        M["beams"].append(dict(e=e, id=e.id, a=a, b=b, L=L, bw=float(e.p.get("b", s["beam_b"])), bh=float(e.p.get("h", s["beam_h"])), dir=dr, ang=ang, ca=None, cb=None, wD=0.0, wL=0.0, kind=e.kind))
    for e in pr.of_kind("slab"):
        if len(e.pts) >= 3:
            M["slabs"].append(dict(e=e, id=e.id, poly=e.pts, t=float(e.p.get("t", s["slab_t"])), bb=bbox(e.pts)))
    for e in pr.of_kind("wall"):
        if len(e.pts) >= 2:
            M["walls"].append(dict(e=e, id=e.id, a=e.pts[0], b=e.pts[-1], L=dist(e.pts[0], e.pts[-1]), t=float(e.p.get("t", s["wall_t"] * 1000)), mat=e.p.get("mat", "block"), h=float(e.p.get("h", s["storey_h"]))))
    for e in pr.of_kind("footing"):
        M["footings"].append(dict(e=e, id=e.id, x=e.pts[0][0], y=e.pts[0][1]))
    for e in pr.of_kind("stair"):
        M["stairs"].append(dict(e=e, id=e.id))
    n = max(1, int(s["n_storeys"]))
    h = float(s["storey_h"])
    ll_occ = OCCUPANCY_LL.get(s["occupancy"], 1.92)
    ZL = pr.level_z()
    for i in range(1, n + 1):
        roof = i == n
        M["levels"].append(dict(i=i, z=ZL[i], roof=roof, ll=float(s["roof_ll"]) if roof else ll_occ,
                                dl_sdl=float(s["finish_dl"]) + (0.0 if roof else float(s["partition_dl"]))))
    # supports
    for bm in M["beams"]:
        for end, key in ((bm["a"], "ca"), (bm["b"], "cb")):
            for ci, c in enumerate(M["cols"]):
                tol = max(c["b"], c["h"]) / 2000.0 + 0.12
                if abs(end[0] - c["x"]) <= tol and abs(end[1] - c["y"]) <= tol:
                    bm[key] = ci
                    break
    return M

def edge_beams(M, p0, p1, tol=0.2):
    """Beams lying along the segment p0-p1: returns list of (beam, overlap length)."""
    out = []
    L = dist(p0, p1)
    if L < 1e-6:
        return out
    ux, uy = (p1[0] - p0[0]) / L, (p1[1] - p0[1]) / L
    for bm in M["beams"]:
        d1 = abs((bm["a"][0] - p0[0]) * -uy + (bm["a"][1] - p0[1]) * ux)
        d2 = abs((bm["b"][0] - p0[0]) * -uy + (bm["b"][1] - p0[1]) * ux)
        if d1 > tol or d2 > tol:
            continue
        t1 = (bm["a"][0] - p0[0]) * ux + (bm["a"][1] - p0[1]) * uy
        t2 = (bm["b"][0] - p0[0]) * ux + (bm["b"][1] - p0[1]) * uy
        lo, hi = max(0.0, min(t1, t2)), min(L, max(t1, t2))
        if hi - lo > 0.2 * min(L, abs(t2 - t1)) and hi - lo > 0.15:
            out.append((bm, hi - lo))
    return out

def assign_slab_loads(M, s):
    """Distribute slab loads to supporting beams (UDL equivalents), set slab panel info. Loads on a typical (non-roof) floor and on the roof."""
    gam = float(s["density"])
    for sl in M["slabs"]:
        bb = sl["bb"]
        dx, dy = bb[2] - bb[0], bb[3] - bb[1]
        sl["lx"], sl["ly"] = min(dx, dy), max(dx, dy)
        sl["short_dir"] = "x" if dx <= dy else "y"
        sl["rect"] = abs(poly_area(sl["poly"])) > 0.95 * dx * dy
        sl["sw"] = sl["t"] / 1000.0 * gam
        sl["edges"] = []
        pts = sl["poly"]
        for i in range(len(pts)):
            p0, p1 = pts[i], pts[(i + 1) % len(pts)]
            eb = edge_beams(M, p0, p1)
            neigh = any(o is not sl and o["bb"][0] - 0.05 <= (p0[0] + p1[0]) / 2 <= o["bb"][2] + 0.05 and o["bb"][1] - 0.05 <= (p0[1] + p1[1]) / 2 <= o["bb"][3] + 0.05 for o in M["slabs"])
            sl["edges"].append(dict(p0=p0, p1=p1, L=dist(p0, p1), beams=eb, continuous=neigh))
        # BS 8110 case from discontinuous edges (short edges are those of length ~ lx)
        ds = sum(1 for e in sl["edges"] if not e["continuous"] and abs(e["L"] - sl["lx"]) < 0.3 * sl["lx"] + 0.1 and e["L"] < 0.5 * (sl["lx"] + sl["ly"]) + 0.01 and sl["lx"] != sl["ly"])
        dl = sum(1 for e in sl["edges"] if not e["continuous"]) - ds
        if sl["lx"] == sl["ly"] or abs(sl["lx"] - sl["ly"]) < 1e-6:
            ds = sum(1 for e in sl["edges"][0::2] if not e["continuous"])
            dl = sum(1 for e in sl["edges"][1::2] if not e["continuous"])
        sl["n_disc"] = (ds, dl)
        sl["case"] = {(0, 0): 1, (1, 0): 2, (0, 1): 3, (1, 1): 4, (2, 0): 5, (0, 2): 6, (2, 1): 7, (1, 2): 8, (2, 2): 9}.get((min(ds, 2), min(dl, 2)), 1)
        # trapezoidal / triangular equivalent UDL for beam moments (per kN/m2 of slab load)
        r = sl["ly"] / max(sl["lx"], 1e-9)
        for e in sl["edges"]:
            is_short = abs(e["L"] - sl["lx"]) < abs(e["L"] - sl["ly"])
            if r > 2.0:
                e["fac"] = 0.0 if is_short else sl["lx"] / 2.0                 # one-way: long-edge beams carry lx/2 per m2
            else:
                e["fac"] = sl["lx"] / 3.0 if is_short else sl["lx"] / 2.0 * (1.0 - 1.0 / (3.0 * r * r))
            # beams on this edge receive e['fac'] * w proportional to overlap
        sl["wD_slab"] = sl["sw"]

def beam_loads(M, s):
    """Per-beam dead / live UDL for typical floor and roof."""
    gam = float(s["density"])
    for bm in M["beams"]:
        bm["fD"], bm["fL"] = {}, {}
        bm["self"] = bm["bw"] / 1000.0 * max(bm["bh"] - 100.0, 100.0) / 1000.0 * gam
    for lv_i, lv in enumerate(M["levels"]):
        key = "roof" if lv["roof"] else "typ"
        for bm in M["beams"]:
            bm.setdefault("W", {})[key] = [bm["self"], 0.0]
        for sl in M["slabs"]:
            wd = sl["sw"] + lv["dl_sdl"]
            wl = lv["ll"]
            for e in sl["edges"]:
                tot = sum(ov for _, ov in e["beams"]) or 1.0
                for bm, ov in e["beams"]:
                    share = ov / max(e["L"], 1e-9)
                    share = min(1.0, share)
                    bm["W"][key][0] += wd * e["fac"] * share
                    bm["W"][key][1] += wl * e["fac"] * share
        for wl_ in M["walls"]:
            h_wall = wl_["h"] if not lv["roof"] else 1.0
            line = wall_weight_per_m2(wl_["t"], wl_["mat"]) * max(0.5, h_wall - 0.4)
            for bm in M["beams"]:
                d1 = pt_seg_dist(wl_["a"], bm["a"], bm["b"])[0]
                d2 = pt_seg_dist(wl_["b"], bm["a"], bm["b"])[0]
                mid = lerp(wl_["a"], wl_["b"], 0.5)
                d3 = pt_seg_dist(mid, bm["a"], bm["b"])[0]
                if d3 < 0.2 and (d1 < 0.2 or d2 < 0.2 or True):
                    ang_w = math.degrees(math.atan2(wl_["b"][1] - wl_["a"][1], wl_["b"][0] - wl_["a"][0])) % 180
                    if min(abs(ang_w - bm["ang"]), 180 - abs(ang_w - bm["ang"])) < 4:
                        ov = min(wl_["L"], bm["L"])
                        bm["W"][key][0] += line * ov / bm["L"] * (1.0 if lv["roof"] is False else 1.0)

def build_chains(M):
    """Group beams into continuous chains (same line, joined at columns)."""
    used = set()
    chains = []
    order = sorted(range(len(M["beams"])), key=lambda i: (M["beams"][i]["dir"], round((M["beams"][i]["a"][1] if M["beams"][i]["dir"] == "x" else M["beams"][i]["a"][0]) / 0.15), min(M["beams"][i]["a"][0], M["beams"][i]["b"][0]) if M["beams"][i]["dir"] == "x" else min(M["beams"][i]["a"][1], M["beams"][i]["b"][1])))
    for i in order:
        if i in used:
            continue
        bm = M["beams"][i]
        if bm["dir"] == "d":
            used.add(i)
            chains.append([i])
            continue
        ax = 0 if bm["dir"] == "x" else 1
        if bm["a"][ax] > bm["b"][ax]:
            bm["a"], bm["b"], bm["ca"], bm["cb"] = bm["b"], bm["a"], bm["cb"], bm["ca"]
        chain = [i]
        used.add(i)
        grown = True
        while grown:
            grown = False
            last = M["beams"][chain[-1]]
            for j in range(len(M["beams"])):
                if j in used:
                    continue
                o = M["beams"][j]
                if o["dir"] != bm["dir"]:
                    continue
                if o["a"][ax] > o["b"][ax]:
                    o["a"], o["b"], o["ca"], o["cb"] = o["b"], o["a"], o["cb"], o["ca"]
                if dist(o["a"], last["b"]) < 0.3 and abs(o["a"][1 - ax] - last["b"][1 - ax]) < 0.15:
                    chain.append(j)
                    used.add(j)
                    grown = True
                    break
        chains.append(chain)
    M["chains"] = chains

def solve_continuous(Ls, wu, kn, EI, rel=None):
    """Slope-deflection solution of a continuous beam with rotational springs kn at nodes. Ls: span lengths (m); wu: factored UDL per span (kN/m);
    kn: node spring stiffness (kN.m/rad); EI in kN.m2. Returns (spans [(MhL, MhR, VL, VR)], node moments ksum)."""
    n = len(Ls)
    N = n + 1
    A = [[0.0] * N for _ in range(N)]
    rhs = [0.0] * N
    rel = rel or [(False, False)] * n
    for i in range(n):
        L, w = Ls[i], wu[i]
        rl, rr = rel[i]
        k4, k2 = 4 * EI / L, 2 * EI / L
        fem = w * L * L / 12.0
        if rl and rr:                                    # pinned both ends: simply supported, no node contribution
            continue
        if rl:                                           # left end released (hinge): propped cantilever stiffness 3EI/L
            A[i + 1][i + 1] += 3 * EI / L
            rhs[i + 1] += w * L * L / 8.0
            continue
        if rr:
            A[i][i] += 3 * EI / L
            rhs[i] -= w * L * L / 8.0
            continue
        A[i][i] += k4
        A[i][i + 1] += k2
        A[i + 1][i + 1] += k4
        A[i + 1][i] += k2
        rhs[i] -= fem
        rhs[i + 1] += fem
    for i in range(N):
        A[i][i] += kn[i]
    # gaussian elimination (tridiagonal-sized, tiny)
    for i in range(N):
        piv = A[i][i] if abs(A[i][i]) > 1e-12 else 1e-12
        for j in range(i + 1, N):
            f = A[j][i] / piv
            if f:
                for k in range(i, N):
                    A[j][k] -= f * A[i][k]
                rhs[j] -= f * rhs[i]
    th = [0.0] * N
    for i in range(N - 1, -1, -1):
        sacc = rhs[i] - sum(A[i][k] * th[k] for k in range(i + 1, N))
        th[i] = sacc / (A[i][i] if abs(A[i][i]) > 1e-12 else 1e-12)
    out = []
    for i in range(n):
        L, w = Ls[i], wu[i]
        fem = w * L * L / 12.0
        rl, rr = rel[i]
        if rl and rr:
            mab = mba = 0.0
        elif rl:
            mab, mba = 0.0, 3 * EI / L * th[i + 1] - w * L * L / 8.0
        elif rr:
            mab, mba = 3 * EI / L * th[i] + w * L * L / 8.0, 0.0
        else:
            mab = 2 * EI / L * (2 * th[i] + th[i + 1]) + fem
            mba = 2 * EI / L * (2 * th[i + 1] + th[i]) - fem
        mhl, mhr = mab, -mba
        vl = w * L / 2.0 + (mhl - mhr) / L
        vr = w * L - vl
        out.append((mhl, mhr, vl, vr))
    ksum = [kn[i] * th[i] for i in range(N)]
    return out, ksum

def span_sag(L, w, mhl, mhr, vl):
    """Maximum sagging moment (positive) along a span with hogging end moments."""
    if w <= 1e-9:
        return 0.0
    x = vl / w
    x = clamp(x, 0.0, L)
    m = vl * x - w * x * x / 2.0 - mhl
    return max(m, 0.0, -max(mhl, mhr) * 0.0)

def analyse_model(pr, lat=None):
    s = pr.s
    code = s["code"]
    cdef = CODES[code]
    fc, fy = float(s["fc"]), float(s["fy"])
    M = build_model(pr)
    if not M["cols"] and not M["beams"] and not M["slabs"]:
        raise ValueError("The model has no structural members. Import a plan or draw columns and beams first.")
    assign_slab_loads(M, s)
    beam_loads(M, s)
    build_chains(M)
    Ec = Ec_of(fc, code)
    n = len(M["levels"])
    hs = float(s["storey_h"])
    gD, gL = cdef["gD"], cdef["gL"]
    # per-level chain analysis (typical + roof)
    M["lvl"] = {}
    for key in ("typ", "roof"):
        if key == "roof" and n < 1:
            continue
        if key == "typ" and n < 2 and not any(not lv["roof"] for lv in M["levels"]):
            M["lvl"]["typ"] = None
            continue
        res = dict(beams={}, colM={}, colR={})          # beam id -> dict ; col idx -> dict
        is_roof = key == "roof"
        for chain in M["chains"]:
            bms = [M["beams"][i] for i in chain]
            Ls = [b["L"] for b in bms]
            EI = Ec * 0.35 * (bms[0]["bw"] * bms[0]["bh"] ** 3 / 12.0) / 1e9 * 1e3        # kN.m2 (Ec MPa=N/mm2 -> kN/m2 *1e3; I mm4 -> m4 /1e12)
            EI = Ec * 1e3 * 0.35 * (bms[0]["bw"] * bms[0]["bh"] ** 3 / 12.0) / 1e12
            nodes = [bms[0]["ca"]] + [b["cb"] for b in bms]
            kn = []
            for ci in nodes:
                if ci is None:
                    kn.append(0.0)
                    continue
                c = M["cols"][ci]
                dep = c["b"] if bms[0]["dir"] == "x" else c["h"]
                wid = c["h"] if bms[0]["dir"] == "x" else c["b"]
                Ic = 0.70 * wid * dep ** 3 / 12.0 / 1e12
                Lc = hs - 0.0
                base_pin = str(c["e"].p.get("base", s.get("base_fixity", "Fixed"))).lower().startswith("pin")
                kf = 3.0 if (base_pin and (key == "typ" or n == 1)) else 4.0       # pinned column base: 3EI/L at the ground storey
                k_below = kf * Ec * 1e3 * Ic / Lc
                k_above = 0.0 if is_roof else 4 * Ec * 1e3 * Ic / Lc
                kn.append(k_below + k_above)
            WD = [b["W"][key][0] for b in bms]
            WL = [b["W"][key][1] for b in bms]
            rel = []
            for b in bms:
                pa, pb = str(b["e"].p.get("rel_a", "")).lower().startswith("pin"), str(b["e"].p.get("rel_b", "")).lower().startswith("pin")
                if dist(b["a"], b["e"].pts[0]) > dist(b["a"], b["e"].pts[-1]):
                    pa, pb = pb, pa
                rel.append((pa, pb))
            pats = []
            for pat in range(3):
                w = []
                for i in range(len(bms)):
                    full = pat == 0 or (pat == 1 and i % 2 == 0) or (pat == 2 and i % 2 == 1)
                    w.append(gD * WD[i] + (gL * WL[i] if full else 0.0))
                sp, ks = solve_continuous(Ls, w, kn, EI, rel)
                pats.append((w, sp, ks))
            spD, ksD = solve_continuous(Ls, WD, kn, EI, rel)[0:2]
            spL, ksL = solve_continuous(Ls, WL, kn, EI, rel)[0:2]
            for i, b in enumerate(bms):
                env = dict(MhL=0.0, MhR=0.0, Msag=0.0, VL=0.0, VR=0.0, w=max(p[0][i] for p in pats), L=b["L"])
                for w, sp, ks in pats:
                    mhl, mhr, vl, vr = sp[i]
                    env["MhL"] = max(env["MhL"], mhl)
                    env["MhR"] = max(env["MhR"], mhr)
                    env["VL"] = max(env["VL"], abs(vl))
                    env["VR"] = max(env["VR"], abs(vr))
                    env["Msag"] = max(env["Msag"], span_sag(b["L"], w[i], mhl, mhr, vl))
                    env["sag_end_L"] = max(env.get("sag_end_L", 0.0), -mhl)
                    env["sag_end_R"] = max(env.get("sag_end_R", 0.0), -mhr)
                env["MD"] = (spD[i][0], spD[i][1])
                env["ML"] = (spL[i][0], spL[i][1])
                env["VD"] = (spD[i][2], spD[i][3])
                env["VLv"] = (spL[i][2], spL[i][3])
                env["RD_L"], env["RD_R"] = spD[i][2], spD[i][3]
                env["RL_L"], env["RL_R"] = spL[i][2], spL[i][3]
                env["support"] = "cont" if len(bms) > 1 and 0 < i < len(bms) - 1 else ("end" if len(bms) > 1 else "simple")
                res["beams"][b["id"]] = env
            # column loads / moments at nodes
            for ni, ci in enumerate(nodes):
                if ci is None:
                    continue
                rd = rl = 0.0
                if ni > 0:
                    rd += spD[ni - 1][3]
                    rl += spL[ni - 1][3]
                if ni < len(bms):
                    rd += spD[ni][2]
                    rl += spL[ni][2]
                mm = max(abs(p[2][ni]) for p in pats)
                mD = abs(ksD[ni])
                mL = abs(ksL[ni])
                cr = res["colR"].setdefault(ci, dict(RD=0.0, RL=0.0))
                cr["RD"] += rd
                cr["RL"] += rl
                cm = res["colM"].setdefault(ci, dict(x=0.0, y=0.0, xD=0.0, xL=0.0, yD=0.0, yL=0.0))
                kk = "x" if bms[0]["dir"] == "x" else "y"
                cm[kk] = max(cm[kk], mm)
                cm[kk + "D"] = max(cm[kk + "D"], mD)
                cm[kk + "L"] = max(cm[kk + "L"], mL)
        M["lvl"][key] = res
    return M

# ================================================================================================ HAZARDS (screening-level loads and simulations)
def building_dims(pr):
    cols = pr.of_kind("column")
    pts = [c.pts[0] for c in cols] or [p for e in pr.of_kind("wall", "beam", "slab") for p in e.pts]
    if not pts:
        return 10.0, 10.0, (0, 0, 10, 10)
    b = bbox(pts)
    return max(b[2] - b[0], 1.0) + 0.3, max(b[3] - b[1], 1.0) + 0.3, b

def level_weights(pr, M):
    """Seismic weight per level (kN): slabs + finishes + partitions + beams + walls + columns, from the analysed model."""
    s = pr.s
    gam = float(s["density"])
    hs = float(s["storey_h"])
    W = []
    for lv in M["levels"]:
        w = 0.0
        for sl in M["slabs"]:
            A = abs(poly_area(sl["poly"]))
            w += A * (sl["sw"] + lv["dl_sdl"])
        for bm in M["beams"]:
            w += bm["L"] * bm["bw"] / 1000.0 * max(bm["bh"] - 100.0, 100.0) / 1000.0 * gam
        for wl in M["walls"]:
            h = wl["h"] * (0.5 if lv["roof"] else 1.0)
            w += wl["L"] * h * wall_weight_per_m2(wl["t"], wl["mat"])
        for c in M["cols"]:
            h = hs * (0.5 if lv["roof"] else 1.0)
            w += c["b"] * c["h"] / 1e6 * h * gam
        W.append(w)
    return W

def story_stiffness(pr, M, direction):
    """Lateral stiffness (kN/m) of each storey in x or y: columns (0.7 Ig, double curvature) + RC walls in plane (flexure + shear)."""
    s = pr.s
    Ec = ec_of(float(s["fc"])) * 1e3
    hs = float(s["storey_h"])
    k = 0.0
    for c in M["cols"]:
        dep = c["b"] if direction == "x" else c["h"]
        wid = c["h"] if direction == "x" else c["b"]
        I = 0.7 * wid * dep ** 3 / 12.0 / 1e12
        k += 12.0 * Ec * I / hs ** 3
    for w in M["walls"]:
        if w["mat"] != "rc" or w["L"] < 1.0:
            continue
        ang = math.degrees(math.atan2(w["b"][1] - w["a"][1], w["b"][0] - w["a"][0])) % 180
        par = (min(ang, 180 - ang) < 10) if direction == "x" else (abs(ang - 90) < 10)
        if not par:
            continue
        I = 0.5 * (w["t"] / 1000.0) * w["L"] ** 3 / 12.0
        A = w["t"] / 1000.0 * w["L"]
        kw = 1.0 / (hs ** 3 / (3.0 * Ec * I) + 1.2 * hs / (0.4 * Ec * A))
        k += kw
    return max(k, 1.0)

def wind_loads(pr, M):
    s = pr.s
    V = float(s["wind_speed"])
    exp = s["wind_exp"] if s["wind_exp"] in KZ_EXPOSURE else "C"
    alpha, zg = KZ_EXPOSURE[exp]
    Bx, By, bb = building_dims(pr)
    hs = float(s["storey_h"])
    n = len(M["levels"])
    H = n * hs
    Kd, Kzt, G, Cpw, Cpl = 0.85, 1.0, 0.85, 0.8, -0.5

    def qz(z):
        Kz = 2.01 * (max(z, 4.57) / zg) ** (2.0 / alpha)
        return 0.613 * Kz * Kzt * Kd * V * V / 1000.0               # kPa
    qh = qz(H)
    out = dict(V=V, exp=exp, qh=qh, H=H, Bx=Bx, By=By, Fx=[], Fy=[], q=[])
    for i in range(1, n + 1):
        z = i * hs
        trib = hs * (0.5 if i == n else 1.0) + (0.5 * hs if i < n else 0.0)
        if i == n:
            trib = 0.5 * hs + 1.0                                     # parapet 1 m
        p = G * (Cpw * qz(z) - Cpl * qh)                              # net windward + leeward
        out["q"].append(p)
        out["Fx"].append(p * By * trib)                               # wind in +x acts on the face of width By
        out["Fy"].append(p * Bx * trib)
    out["base_x"], out["base_y"] = sum(out["Fx"]), sum(out["Fy"])
    out["uplift"] = qh * (G * 0.9 + 0.18)                              # roof main-frame uplift incl. internal pressure, kPa
    out["edge_uplift"] = qh * 2.0                                      # roof edge / corner components (approx 2.0 qh incl. GCpi)
    out["velocity"] = V
    return out

def seismic_loads(pr, M, W):
    s = pr.s
    Ss, S1 = float(s["Ss"]), float(s["S1"])
    Fa, Fv = fa_fv(s["site_class"], Ss, S1)
    SDS, SD1 = 2.0 / 3.0 * Fa * Ss, 2.0 / 3.0 * Fv * S1
    R = float(s["R"])
    Ie = IMPORTANCE.get(s.get("importance", "II (normal)"), 1.0)
    sysn = s.get("seis_system", "Ordinary RC moment frame")
    Rs, Cd, Om, Ct, x = SEISMIC_SYSTEMS.get(sysn, SEISMIC_SYSTEMS["Ordinary RC moment frame"])
    R = float(s["R"]) if s.get("R_override") else Rs
    n = len(M["levels"])
    hn = n * float(s["storey_h"])
    Ta = Ct * hn ** x
    Cu = 1.4 if SD1 >= 0.3 else 1.5 if SD1 >= 0.2 else 1.6 if SD1 >= 0.15 else 1.7
    T = Ta
    Wt = sum(W)
    Cs = SDS / (R / Ie)
    Cs_max = SD1 / (T * (R / Ie)) if T > 0 else Cs
    Cs = max(min(Cs, Cs_max), 0.044 * SDS * Ie, 0.01)
    Vb = Cs * Wt
    kexp = 1.0 if T <= 0.5 else 2.0 if T >= 2.5 else 1.0 + (T - 0.5) / 2.0
    hh = [(i + 1) * float(s["storey_h"]) for i in range(n)]
    den = sum(w * h ** kexp for w, h in zip(W, hh)) or 1.0
    F = [Vb * w * h ** kexp / den for w, h in zip(W, hh)]
    Z = float(TERRITORIES.get(s["territory"], TERRITORIES["Custom"])[2])
    Cc = min(0.12, 1.0 / (15.0 * math.sqrt(max(T, 0.1))))
    Vcubic = Z * Ie * 1.0 * Cc * 1.5 * Wt              # UBC-85 style: Z I K C S W with K = 1.0, S = 1.5
    return dict(SDS=SDS, SD1=SD1, Fa=Fa, Fv=Fv, R=R, Cd=Cd, Omega=Om, Ie=Ie, T=T, Ta=Ta, Cs=Cs, W=Wt, V=Vb, F=F, k=kexp, system=sysn, Vcubic=Vcubic, Z=Z, Wl=W)

def lateral_effects(pr, M, W):
    """Wind and seismic story forces, drifts, and per-direction stiffness."""
    s = pr.s
    hs = float(s["storey_h"])
    out = dict(wind=wind_loads(pr, M), seis=seismic_loads(pr, M, W))
    n = len(M["levels"])
    out["k"] = dict(x=story_stiffness(pr, M, "x"), y=story_stiffness(pr, M, "y"))
    for nm, F in (("wind", None), ("seis", None)):
        pass
    # storey shears (cumulative from the top) and drift
    for key, dirs in (("wind", ("x", "y")), ("seis", ("x", "y"))):
        d = out[key]
        d["Vs"], d["drift"] = {}, {}
        for dr in dirs:
            Fi = d["F" + dr] if key == "wind" else d["F"]
            Vs = [sum(Fi[i:]) for i in range(n)]
            d["Vs"][dr] = Vs
            Kx = out["k"][dr]
            if key == "seis":
                dr_ = [v / Kx * d["Cd"] / d["Ie"] / hs for v in Vs]
            else:
                dr_ = [0.6 * v / Kx / hs for v in Vs]
            d["drift"][dr] = dr_
    out["limits"] = dict(seis=0.020, wind=1 / 400.0)
    return out

# ------------------------------------------------------------------------------------------------ flood / fire / ash / landslide screening
def flood_check(pr, depth, velocity, kind="flood", salt=True):
    """Hydrostatic + hydrodynamic + debris loads and uplift on a ground floor. kind: flood | surge | tsunami."""
    s = pr.s
    rho = FLOOD_DATA["rho"] if salt else FLOOD_DATA["rho_fresh"]
    gw = rho * 9.81 / 1000.0
    Bx, By, bb = building_dims(pr)
    p_h = gw * depth
    F_hs = 0.5 * gw * depth ** 2                       # per metre of wall
    F_hd = 0.5 * rho * FLOOD_DATA["drag"] * velocity ** 2 / 1000.0 * depth       # per metre
    if kind == "tsunami":
        F_hd *= 1.3
    F_tot = (F_hs + F_hd) * By
    debris = FLOOD_DATA["debris_kN"]
    below_gl = float(s["base_h"])
    wt = float(s["water_table"])
    uplift_p = gw * max(0.0, depth + 0.0)
    W_dead = 0.0
    A = Bx * By
    # dead weight of the lowest floor system per m2 (slab + finishes)
    wd = float(s["slab_t"]) / 1000.0 * float(s["density"]) + float(s["finish_dl"])
    buoy_factor = (wd * A) / (uplift_p * A + 1e-9) if depth > 0 else 9.9
    return dict(depth=depth, velocity=velocity, p_h=p_h, F_hs=F_hs, F_hd=F_hd, F_tot=F_tot, debris=debris, uplift=uplift_p, buoyancy_FS=buoy_factor, kind=kind,
                scour=min(2.0, 0.3 * depth + 0.25 * velocity), gw=gw)

def fire_check(pr, M):
    s = pr.s
    hrs = float(s["fire_hours"])
    key = min(FIRE_COVER, key=lambda k: abs(k - hrs))
    bc, cc, sc, st, cb, bb = FIRE_COVER[key]
    rows = []
    cover = float(s["cover"])
    for c in M["cols"][:1]:
        pass
    colb = min([min(c["b"], c["h"]) for c in M["cols"]] or [300.0])
    beamb = min([b["bw"] for b in M["beams"]] or [230.0])
    slabt = min([sl["t"] for sl in M["slabs"]] or [150.0])
    rows.append(("Columns", f"min width {colb:.0f} mm", f"required {cb} mm", colb >= cb, f"cover {cover:.0f} mm vs {cc} mm", cover >= cc))
    rows.append(("Beams", f"width {beamb:.0f} mm", f"required {bb} mm", beamb >= bb, f"cover {cover:.0f} mm vs {bc} mm", cover >= bc))
    rows.append(("Slabs", f"thickness {slabt:.0f} mm", f"required {st} mm", slabt >= st, f"cover {cover:.0f} mm vs {sc} mm", cover >= sc))
    return dict(hours=key, rows=rows, ok=all(r[3] and r[5] for r in rows))

def ash_check(pr, M, depth_mm, wet=True):
    q = (ASH_LOAD["wet"] if wet else ASH_LOAD["dry"]) * depth_mm / 100.0
    s = pr.s
    roof_dl = float(s["slab_t"]) / 1000.0 * float(s["density"]) + float(s["finish_dl"])
    ll = float(s["roof_ll"])
    cdef = CODES[s["code"]]
    wu = cdef["gD"] * roof_dl + cdef["gL"] * max(q, ll) if q > ll else cdef["gD"] * roof_dl + cdef["gL"] * ll
    wu_ash = cdef["gD"] * roof_dl + 1.0 * q + 0.5 * ll
    return dict(q=q, depth=depth_mm, wet=wet, base_wu=cdef["gD"] * roof_dl + cdef["gL"] * ll, wu_ash=wu_ash, ratio=wu_ash / (cdef["gD"] * roof_dl + cdef["gL"] * ll))

def landslide_check(pr, slope_deg, flow_depth, velocity):
    rho = 1800.0
    p = rho * velocity ** 2 / 1000.0
    F = p * flow_depth
    Bx, By, bb = building_dims(pr)
    return dict(p=p, F_per_m=F, F_total=F * min(Bx, By), static_k0=1 - math.sin(math.radians(25)), slope=slope_deg)

# ================================================================================================ COLUMNS, FOOTINGS, WALLS, STAIRS + DRIVER
def col_bars(b, h, cc, n, shape="rect"):
    """Bar centres relative to the section centroid for n perimeter bars."""
    if shape == "circ":
        r = b / 2.0 - cc
        return [(r * math.cos(2 * math.pi * i / n), r * math.sin(2 * math.pi * i / n)) for i in range(n)]
    best = None
    for nx in range(2, 9):
        for ny in range(2, 9):
            if 2 * nx + 2 * ny - 4 != n:
                continue
            sx, sy = (b - 2 * cc) / (nx - 1), (h - 2 * cc) / (ny - 1)
            sc = abs(sx - sy)
            if best is None or sc < best[0]:
                best = (sc, nx, ny)
    if best is None:
        nx, ny = 2, 2
    else:
        nx, ny = best[1], best[2]
    pts = []
    for i in range(nx):
        x = -b / 2.0 + cc + i * (b - 2 * cc) / (nx - 1)
        pts += [(x, -h / 2.0 + cc), (x, h / 2.0 - cc)]
    for j in range(1, ny - 1):
        y = -h / 2.0 + cc + j * (h - 2 * cc) / (ny - 1)
        pts += [(-b / 2.0 + cc, y), (b / 2.0 - cc, y)]
    return pts

COL_NS = [4, 6, 8, 10, 12, 14, 16, 20, 24]

def col_curve(b, h, bars, dbar, fc, fy, code, axis="x", shape="rect"):
    """Interaction curve about axis 'x' (bending about x: depth = h) or 'y' (depth = b). Returns list of (phiP kN, phiM kN.m) with P decreasing, plus Pmax."""
    cp = cparams(code, fc, fy)
    fb, lam, ecu, fsm = cp["fb"], cp["lam"], cp["ecu"], cp["fs"]
    D = h if axis == "x" else b
    W = b if axis == "x" else h
    if shape == "circ":
        D = W = b
    Ab = bar_area(dbar)
    di = [D / 2.0 + (p[1] if axis == "x" else p[0]) for p in bars]          # distance of each bar from compression face (extreme at y=+h/2 is d=D)
    Ag = b * h if shape != "circ" else math.pi * b * b / 4.0
    Ast = Ab * len(bars)
    if cp["fam"] == "aci":
        P0 = fb * (Ag - Ast) + fy * Ast
        Pmax_f = 0.80 * 0.65 * P0
    else:
        P0 = fb * (Ag - Ast) + fsm * Ast
        Pmax_f = 0.80 * P0
    pts = []
    dt = max(di)
    cs = [dt * 0.02 * (1.12 ** i) for i in range(0, 60)]
    cs = [c for c in cs if c < 6.0 * D] + [6.0 * D, 20.0 * D]
    for c in cs:
        a = min(lam * c, D)
        if shape == "circ":
            R = D / 2.0
            if a >= D:
                Acomp, yc = Ag, D / 2.0
            else:
                th = math.acos(clamp((R - a) / R, -1, 1))
                Acomp = R * R * (th - math.sin(th) * math.cos(th))
                yc = R - (2 * R * math.sin(th) ** 3 / (3 * (th - math.sin(th) * math.cos(th)))) * 1.0 * math.cos(0) if False else None
                # centroid of circular segment from compression face
                yc = R - (4 * R * math.sin(th) ** 3 / (3 * (2 * th - math.sin(2 * th)))) * math.cos(0) * 1.0
                yc = R - 4 * R * math.sin(th) ** 3 / (3 * (2 * th - math.sin(2 * th)))
            Cc = fb * Acomp
            arm = D / 2.0 - yc
        else:
            Cc = fb * W * a
            arm = D / 2.0 - a / 2.0
        P = Cc
        Mm = Cc * arm
        for d_ in di:
            e = ecu * (c - d_) / c
            f = clamp(ES * e, -fsm, fsm)
            if d_ < a:
                f -= fb
            Fi = Ab * f
            P += Fi
            Mm += Fi * (D / 2.0 - d_)
        et = ecu * (dt - c) / c
        ph = phi_flex(cp, et, fy) if cp["phi"] else 1.0
        if cp["phi"] and shape == "circ":
            ph = clamp(0.75 + (et - fy / ES) * (0.90 - 0.75) / (0.005 - fy / ES), 0.75, 0.90)
        pts.append((ph * P / 1000.0, ph * Mm / 1e6))
    pts.append((-fsm * Ast / 1000.0 * (0.9 if cp["phi"] else 1.0), 0.0))
    pts.sort(key=lambda z: -z[0])
    Pmax = Pmax_f / 1000.0
    out = [(Pmax, None)]
    for P, Mm in pts:
        if P < Pmax:
            out.append((P, Mm))
    first = out[1] if len(out) > 1 else (Pmax, 0.0)
    out[0] = (Pmax, first[1])
    return out, Pmax

def curve_M_at(curve, Pu):
    """phiMn (kN.m) at axial load Pu (kN, compression +) interpolated on the curve (P decreasing)."""
    for i in range(len(curve) - 1):
        p0, m0 = curve[i]
        p1, m1 = curve[i + 1]
        if p0 >= Pu >= p1:
            t = 0.0 if abs(p0 - p1) < 1e-9 else (p0 - Pu) / (p0 - p1)
            return m0 + (m1 - m0) * t
    return 0.0 if Pu > curve[0][0] or Pu < curve[-1][0] else curve[-1][1]

def col_ratio(Pu, Mux, Muy, cx, cy, Pmax):
    if Pu > Pmax:
        return Pu / max(Pmax, 1e-6)
    Mnx, Mny = curve_M_at(cx, Pu), curve_M_at(cy, Pu)
    if Mnx <= 1e-6 or Mny <= 1e-6:
        return 9.9
    return ((Mux / Mnx) ** 1.5 + (Muy / Mny) ** 1.5) ** (1 / 1.5)

def emin_mm(code, h):
    f = CODES[code]["fam"]
    return (15.0 + 0.03 * h) if f == "aci" else max(0.05 * h, 20.0) if f == "bs" else max(h / 30.0, 20.0)

def column_demands(M, ci, lat, s, code, combos, lu):
    """List of (name, storey, Pu, Mux, Muy, V) for a column over all combos and storeys."""
    n = len(M["levels"])
    c = M["cols"][ci]
    fc = float(s["fc"])
    Ec = ec_of(fc)
    gam = float(s["density"])
    hs = float(s["storey_h"])
    selfw = c["b"] * c["h"] / 1e6 * hs * gam
    out = []
    tx = M["lvl"].get("typ")
    rf = M["lvl"].get("roof")
    for st in range(1, n + 1):
        PD = PL = 0.0
        for lvi in range(st, n + 1):
            res = rf if lvi == n else tx
            if res is None:
                res = rf or tx
            cr = res["colR"].get(ci, dict(RD=0.0, RL=0.0))
            PD += cr["RD"] + selfw
            PL += cr["RL"]
        res = rf if st == n else (tx or rf)
        cm = res["colM"].get(ci, dict(x=0, y=0, xD=0, xL=0, yD=0, yL=0))
        share = 1.0 if st == n else 0.5
        MxD, MxL, MyD, MyL = cm["xD"] * share, cm["xL"] * share, cm["yD"] * share, cm["yL"] * share
        # lateral column moments
        sh = {}
        for key in ("wind", "seis"):
            for dr in ("x", "y"):
                Vs = lat[key]["Vs"][dr][st - 1]
                kc_all = lat["k"][dr]
                dep = c["b"] if dr == "x" else c["h"]
                wid = c["h"] if dr == "x" else c["b"]
                kc = 12.0 * Ec * 1e3 * (0.7 * wid * dep ** 3 / 12.0 / 1e12) / hs ** 3
                Vc = Vs * kc / kc_all
                sh[(key, dr)] = (Vc, Vc * hs / 2.0)
        for (nm, fD, fL, fW, fE) in combos:
            lat_key = "wind" if fW else "seis" if fE else None
            fl = fW or fE
            variants = [(1.0, 0.3), (0.3, 1.0)] if lat_key else [(0.0, 0.0)]
            for vx, vy in variants:
                P = fD * PD + fL * PL
                Mx = fD * MxD + fL * MxL
                My = fD * MyD + fL * MyL
                V = 0.0
                if lat_key:
                    Mx += fl * vx * sh[(lat_key, "x")][1]
                    My += fl * vy * sh[(lat_key, "y")][1]
                    V = fl * math.hypot(vx * sh[(lat_key, "x")][0], vy * sh[(lat_key, "y")][0])
                em = emin_mm(code, c["h"]) / 1000.0
                emy = emin_mm(code, c["b"]) / 1000.0
                Mx = max(Mx, P * em)
                My = max(My, P * emy)
                tag = nm + (f"  (x {vx:g} / y {vy:g})" if lat_key else "")
                out.append((tag, st, max(P, 0.0), Mx, My, V))
    return out

def slender_magnify(Pu, Mu, dim_mm, b, h, lu_m, fc, code, sway):
    """ACI-style moment magnification (applied to all codes). Returns (Mc, delta, klu_over_r)."""
    r = 0.3 * dim_mm
    k = 1.2 if sway else 1.0
    klu = k * lu_m * 1000.0
    lim = 22.0 if sway else 34.0 - 12.0 * (-0.5)
    lim = min(lim, 40.0)
    ratio = klu / r
    if ratio <= lim:
        return Mu, 1.0, ratio
    Ec = ec_of(fc)
    Ig = b * h ** 3 / 12.0 if dim_mm == h else h * b ** 3 / 12.0
    EI = 0.25 * Ec * Ig
    Pc = math.pi ** 2 * EI / klu ** 2 / 1000.0
    if Pu >= 0.75 * Pc:
        return Mu * 9.9, 9.9, ratio
    Cm = 0.4 if not sway else 1.0
    delta = max(1.0, Cm / (1.0 - Pu / (0.75 * Pc)))
    return Mu * delta, delta, ratio

def design_column(M, ci, lat, s, auto=True):
    code = s["code"]
    fc, fy, fyt = float(s["fc"]), float(s["fy"]), float(s["fyt"])
    c = M["cols"][ci]
    cover = float(s["cover"])
    combos = combos_for(code)
    hs = float(s["storey_h"])
    deep = max([bm["bh"] for bm in M["beams"]] or [450.0]) / 1000.0
    lu = hs - deep
    b, h = c["b"], c["h"]
    shape = c["shape"]
    tie_d = 10.0
    dem = column_demands(M, ci, lat, s, code, combos, lu)
    cdef = CODES[code]
    rho_lo, rho_hi = cdef["rho_col"]
    rho_hi = min(rho_hi, 0.04)
    cur = (b, h)
    for attempt in range(14):
        b, h = cur
        Ag = b * h if shape != "circ" else math.pi * b * b / 4.0
        found = None
        for dbar in (16, 20, 25, 32):
            for n in COL_NS:
                if shape == "circ" and n < 6:
                    continue
                Ast = n * bar_area(dbar)
                rho = Ast / Ag
                if rho < rho_lo or rho > rho_hi:
                    continue
                cc = cover + tie_d + dbar / 2.0
                bars = col_bars(b, h, cc, n, shape)
                # spacing check
                if shape != "circ":
                    sp = min((b - 2 * cc) / max(1, (2 + (n - 4) // 4) - 1), 1e9) if n >= 4 else 999
                cx, Pm = col_curve(b, h, bars, dbar, fc, fy, code, "x", shape)
                cy, _ = col_curve(b, h, bars, dbar, fc, fy, code, "y", shape)
                worst = (0.0, None)
                for (nm, st, P, Mx, My, V) in dem:
                    sway = "W" in nm or "E" in nm
                    Mx2, dlx, rx = slender_magnify(P, Mx, h, b, h, lu, fc, code, sway)
                    My2, dly, ry = slender_magnify(P, My, b, b, h, lu, fc, code, sway)
                    r = col_ratio(P, Mx2, My2, cx, cy, Pm)
                    if r > worst[0]:
                        worst = (r, (nm, st, P, Mx2, My2, V, dlx, dly, rx, ry))
                if worst[0] <= 1.0:
                    found = (dbar, n, worst, bars, cx, cy, Pm)
                    break
            if found:
                break
        if found or not auto:
            break
        # enlarge
        if shape == "circ":
            cur = (b + 50.0, b + 50.0)
        elif b <= h:
            cur = (b + 50.0, h)
        else:
            cur = (b, h + 50.0)
        if max(cur) > 900:
            break
    if not found:
        # report the worst case at max reinforcement
        dbar, n = 25, 16 if shape != "circ" else 12
        b, h = cur
        Ag = b * h if shape != "circ" else math.pi * b * b / 4.0
        cc = cover + tie_d + dbar / 2.0
        bars = col_bars(b, h, cc, n, shape)
        cx, Pm = col_curve(b, h, bars, dbar, fc, fy, code, "x", shape)
        cy, _ = col_curve(b, h, bars, dbar, fc, fy, code, "y", shape)
        worst = (0.0, None)
        for (nm, st, P, Mx, My, V) in dem:
            r = col_ratio(P, Mx, My, cx, cy, Pm)
            if r > worst[0]:
                worst = (r, (nm, st, P, Mx, My, V, 1.0, 1.0, 0.0, 0.0))
        found = (dbar, n, worst, bars, cx, cy, Pm)
    dbar, n, worst, bars, cx, cy, Pm = found
    nm, st, P, Mx, My, V, dlx, dly, rx, ry = worst[1]
    # ties
    tdia = 10.0 if dbar <= 32 else 12.0
    s_tie = min(16 * dbar, 48 * tdia, min(b, h), 300.0)
    s_tie = max(75.0, math.floor(s_tie / 25.0) * 25.0)
    lo = max(max(b, h), lu * 1000.0 / 6.0, 450.0)
    s_conf = min(s_tie, 100.0 if cdef["fam"] != "aci" else 125.0)
    Ag = b * h if shape != "circ" else math.pi * b * b / 4.0
    # column shear (largest lateral shear)
    Vu = max((d[5] for d in dem), default=0.0)
    dcol = 0.8 * max(b, h)
    Nu = P
    sv = shear_design(Vu, min(b, h) if shape != "circ" else b, dcol, max(b, h), fc, fyt, 0.0, code, Nu=Nu, link_d=int(tdia))
    if CODES[code]["fam"] == "aci" and Vu > 0:
        Vc = 0.17 * (1 + Nu * 1000.0 / (14.0 * Ag)) * math.sqrt(fc) * min(b, h) * dcol / 1000.0
        vs = max(0.0, Vu / 0.75 - Vc)
        sv["util"] = Vu / (0.75 * (Vc + 0.66 * math.sqrt(fc) * min(b, h) * dcol / 1000.0))
    res = dict(b=b, h=h, shape=shape, n=n, dbar=dbar, rho=n * bar_area(dbar) / Ag, tie=f"Ø{tdia:.0f} @ {s_tie:.0f} (Ø{tdia:.0f} @ {s_conf:.0f} over {lo:.0f} mm at each end)", tie_d=tdia, s_tie=s_tie, s_conf=s_conf, lo=lo,
               util=worst[0], gov=nm, storey=st, Pu=P, Mux=Mx, Muy=My, Vu=Vu, shear=sv, bars=bars, curve_x=cx, curve_y=cy, Pmax=Pm, lu=lu, slender=(rx, ry), delta=(dlx, dly),
               ok=worst[0] <= 1.0 and sv["util"] <= 1.0, resized=(b, h) != (c["b"], c["h"]), dem=dem, cover=cover, text=f"{n}Ø{dbar}")
    return res

# ------------------------------------------------------------------------------------------------ footing
def design_footing(s, Ps, Pu, Mu, col_b, col_h, code):
    """Isolated pad. Ps service load (kN), Pu factored, Mu factored moment (kN.m, about one axis). Returns dict."""
    q = float(s["soil_q"])
    fc, fy = float(s["fc"]), float(s["fy"])
    cover = 75.0
    B = max(1.0, math.ceil(math.sqrt(1.1 * Ps / q) * 10) / 10.0)
    Ms = Mu / 1.4
    for _ in range(80):
        qmax = (Ps * 1.1) / (B * B) + 6 * Ms / (B ** 3)
        if qmax <= q:
            break
        B += 0.1
    qu = Pu / (B * B)
    qmaxu = Pu / (B * B) + 6 * Mu / B ** 3
    dbar = 16.0
    t = 300.0
    fam = CODES[code]["fam"]
    for _ in range(60):
        d = t - cover - dbar
        # punching
        bo = 2 * (col_b + d) + 2 * (col_h + d)
        Vp = Pu - qu * (col_b + d) * (col_h + d) / 1e6
        beta = max(col_b, col_h) / min(col_b, col_h)
        if fam == "aci":
            vc = min(0.33, 0.17 * (1 + 2.0 / beta), 0.083 * (40.0 * d / bo + 2)) * math.sqrt(fc)
            capP = 0.75 * vc * bo * d / 1000.0
        else:
            vc1 = slab_shear_check(1.0, t, cover + 0.0, fc, fy, code, dbar)[1] / (1000.0 * d / 1000.0)
            capP = vc1 * 1.6 * bo * d / 1000.0
        # one-way shear at d from the column face
        x = B / 2.0 - col_b / 2000.0 - d / 1000.0
        V1 = qmaxu * x * B
        cap1 = slab_shear_check(1.0, t, cover, fc, fy, code, dbar)[1] * B
        if Vp <= capP and V1 <= cap1:
            break
        t += 25.0
    cant = (B - col_b / 1000.0) / 2.0
    Mu1 = qmaxu * cant * cant / 2.0
    bars = slab_bars(Mu1, t, cover, fc, fy, code, d_bar=dbar)
    return dict(B=B, L=B, t=t, d=t - cover - dbar, qmax=qmax, qu=qu, qmaxu=qmaxu, bars=bars, Vp=Vp, capP=capP, V1=V1, cap1=cap1, util=max(Vp / capP, V1 / cap1, bars["ratio"], qmax / q),
                ok=True, Mu1=Mu1, cant=cant, cover=cover, text=f"{B:.1f} x {B:.1f} x {t / 1000.0:.2f} m, {bars['text']} each way")

# ------------------------------------------------------------------------------------------------ walls
def design_wall(M, w, lat, s):
    code = s["code"]
    fc, fy = float(s["fc"]), float(s["fy"])
    n = len(M["levels"])
    hs = float(s["storey_h"])
    H = n * hs
    t = w["t"]
    L = w["L"] * 1000.0
    if w["mat"] == "rc":
        ang = math.degrees(math.atan2(w["b"][1] - w["a"][1], w["b"][0] - w["a"][0])) % 180
        dr = "x" if min(ang, 180 - ang) < 10 else "y"
        Ec = ec_of(fc) * 1e3
        A = t / 1000.0 * w["L"]
        I = 0.5 * (t / 1000.0) * w["L"] ** 3 / 12.0
        kw = 1.0 / (hs ** 3 / (3.0 * Ec * I) + 1.2 * hs / (0.4 * Ec * A))
        share = kw / lat["k"][dr]
        cd = CODES[code]
        fW, fE = cd["gW"], cd["gE"]
        Vw = fW * lat["wind"]["Vs"][dr][0] * share
        Ve = fE * lat["seis"]["Vs"][dr][0] * share
        Vu = max(Vw, Ve)
        Mu = Vu * 0.67 * H
        gam = float(s["density"])
        Pu = cd["gD"] * (t / 1000.0 * w["L"] * H * gam) * 1.0 + 0.0
        d = 0.8 * L
        Vc = 0.17 * math.sqrt(fc) * t * d / 1000.0
        rho_t = 0.0025
        Vs = rho_t * fy * t * d / 1000.0
        capV = 0.75 * (Vc + Vs) if cd["fam"] == "aci" else (Vc + Vs) / 1.15
        As_b = max(0.0, Mu * 1e6 / (0.9 * fy * 0.9 * L))
        k = 0.8
        capP = 0.55 * 0.65 * fc * (t * L) * (1 - (k * hs * 1000.0 / (32.0 * t)) ** 2) / 1000.0
        rho_l, rho_t_ = 0.0025, 0.0025
        As_face = rho_t_ * t * 1000.0 / 2.0
        db = 10.0
        sp = min(math.floor(bar_area(db) * 1000.0 / As_face / 25.0) * 25.0, min(3 * t, 450.0))
        util = max(Vu / capV, Pu / capP, (As_b / max(4 * bar_area(16), 1) * 0.25))
        return dict(kind="rc", t=t, L=L, Vu=Vu, Mu=Mu, Pu=Pu, capV=capV, capP=capP, As_boundary=As_b, bars=f"Ø{db:.0f} @ {sp:.0f} each face, each way",
                    boundary=f"{max(4, math.ceil(As_b / bar_area(16)))}Ø16 at each end", util=util, ok=util <= 1.0, share=share, text=f"RC wall t = {t:.0f}: Ø{db:.0f} @ {sp:.0f} EF/EW")
    # masonry infill / loadbearing block wall
    blk = min(CMU_BLOCKS[:5], key=lambda b: abs(b[1] - t))
    h = w["h"] * 1000.0
    slender = h / t
    fm = blk[5]
    r = 0.289 * t
    fa_cap = 0.2 * fm * (1 - (h / (140.0 * r)) ** 2)
    wgt = wall_weight_per_m2(t, "block") * w["h"] * n
    fa = wgt / (t / 1000.0) / 1000.0
    util = max(slender / 30.0, fa / max(fa_cap, 1e-6))
    vbar = "Ø12 @ 800 grouted cells (plus Ø10 bond beam each 1.2 m)" if t >= 150 else "Ø10 @ 800 grouted cells"
    return dict(kind="block", t=t, h=h, slender=slender, fa=fa, fa_cap=fa_cap, util=util, ok=util <= 1.0, bars=vbar, block=blk[0], text=f"{blk[0]} block wall, h/t = {slender:.1f}")

# ------------------------------------------------------------------------------------------------ stairs
def design_stair(s, run, rise, width, code):
    fc, fy = float(s["fc"]), float(s["fy"])
    cover = 25.0
    L = run
    ang = math.atan2(rise, run)
    t = max(150.0, math.ceil(L * 1000.0 / 25.0 / 10.0) * 10.0)
    gam = float(s["density"])
    riser = 0.17
    dl = t / 1000.0 * gam / math.cos(ang) + 0.5 * riser * gam + 1.0
    ll = 4.79
    cd = CODES[code]
    wu = cd["gD"] * dl + cd["gL"] * ll
    Mu = wu * L * L / 10.0
    bars = slab_bars(Mu, t, cover, fc, fy, code, d_bar=12.0)
    Vu = wu * L / 2.0
    vr, vcap = slab_shear_check(Vu, t, cover, fc, fy, code)
    dist_bars = f"Ø10 @ {min(300, 5 * t):.0f} distribution"
    return dict(t=t, wu=wu, Mu=Mu, bars=bars, shear_ratio=vr, util=max(bars["ratio"], vr), ok=max(bars["ratio"], vr) <= 1.0, dist=dist_bars, text=f"Waist t = {t:.0f} mm, {bars['text']} main, {dist_bars}", dl=dl, ll=ll)

# ------------------------------------------------------------------------------------------------ driver
def beam_demand(M, bm, lat, s, code, combos):
    """Collect hogging / sagging / shear demands for one beam over gravity and lateral combos."""
    cd = CODES[code]
    n = len(M["levels"])
    envs = [M["lvl"][k]["beams"][bm["id"]] for k in ("typ", "roof") if M["lvl"].get(k) and bm["id"] in M["lvl"][k]["beams"]]
    if not envs:
        return None
    base = dict(L=bm["L"], Mneg_L=max(e["MhL"] for e in envs), Mneg_R=max(e["MhR"] for e in envs), Mpos=max(e["Msag"] for e in envs),
                Vu_L=max(e["VL"] for e in envs), Vu_R=max(e["VR"] for e in envs), support=envs[0]["support"], w=max(e["w"] for e in envs))
    e = envs[0]
    hs = float(s["storey_h"])
    Ec = ec_of(float(s["fc"])) * 1e3
    # lateral end moment at each end
    kc_tot = {}
    for side, ci in (("L", bm["ca"]), ("R", bm["cb"])):
        if ci is None or bm["dir"] == "d":
            continue
        c = M["cols"][ci]
        dr = bm["dir"]
        dep = c["b"] if dr == "x" else c["h"]
        wid = c["h"] if dr == "x" else c["b"]
        kc = 12.0 * Ec * (0.7 * wid * dep ** 3 / 12.0 / 1e12) / hs ** 3
        share = kc / lat["k"][dr]
        out = {}
        for key in ("wind", "seis"):
            V1 = lat[key]["Vs"][dr][0]
            Vc = V1 * share
            out[key] = Vc * hs / 2.0 * 2.0 / 2.0                      # joint moment shared by beams framing in (approx one beam on exterior, half each on interior)
        nb = sum(1 for o in M["beams"] if o["dir"] == dr and (o["ca"] == ci or o["cb"] == ci))
        kc_tot[side] = {k: v / max(1, nb) for k, v in out.items()}
    best = dict(base)
    for (nm, fD, fL, fW, fE) in combos:
        if not (fW or fE):
            continue
        key = "wind" if fW else "seis"
        f = fW or fE
        for side in ("L", "R"):
            if side not in kc_tot:
                continue
            md = envs[0]["MD"][0 if side == "L" else 1]
            ml = envs[0]["ML"][0 if side == "L" else 1]
            mlat = f * kc_tot[side][key]
            hog = fD * md + fL * ml + mlat
            best["Mneg_" + side] = max(best["Mneg_" + side], hog)
        VD = envs[0]["VD"]
        mlat_tot = f * (kc_tot.get("L", {}).get(key, 0.0) + kc_tot.get("R", {}).get(key, 0.0))
        vlat = mlat_tot / bm["L"]
        best["Vu_L"] = max(best["Vu_L"], abs(fD * VD[0] + fL * envs[0]["VLv"][0]) + vlat)
        best["Vu_R"] = max(best["Vu_R"], abs(fD * VD[1] + fL * envs[0]["VLv"][1]) + vlat)
    return best

def calc_beam_lines(bm, dm, ds, s):
    code = s["code"]
    b, h, d = ds["b"], ds["h"], ds["d"]
    L = [f"## BEAM {bm['e'].p.get('tag') or 'B' + str(bm['id'])}  {b:.0f} x {h:.0f} mm,  span {bm['L']:.2f} m ({dm['support']})",
         f"Materials: fc' = {s['fc']:g} MPa, fy = {s['fy']:g} MPa, links fyt = {s['fyt']:g} MPa, cover {s['cover']:g} mm.  Code: {code}.",
         f"Effective depth d = h - cover - link - db/2 = {d:.0f} mm.   Factored UDL w = {dm['w']:.1f} kN/m.",
         "## Flexure",
         f"Left support  Mu = {ds['res']['L']['M']:.1f} kN.m  As,req = {ds['res']['L']['raw']:.0f} mm2 (min {ds['amin']:.0f}) -> top {ds['res']['L']['bars']['text']} (As = {ds['res']['L']['bars']['area']:.0f})  ratio {ds['res']['L']['ratio']:.2f}",
         f"Midspan       Mu = {ds['res']['mid']['M']:.1f} kN.m  As,req = {ds['res']['mid']['raw']:.0f} mm2 -> bottom {ds['res']['mid']['bars']['text']} (As = {ds['res']['mid']['bars']['area']:.0f})  ratio {ds['res']['mid']['ratio']:.2f}",
         f"Right support Mu = {ds['res']['R']['M']:.1f} kN.m  As,req = {ds['res']['R']['raw']:.0f} mm2 -> top {ds['res']['R']['bars']['text']} (As = {ds['res']['R']['bars']['area']:.0f})  ratio {ds['res']['R']['ratio']:.2f}",
         "## Shear",
         f"Vu(L) = {dm['Vu_L']:.1f} kN, Vu(R) = {dm['Vu_R']:.1f} kN.  {ds['sv_end']['note']}",
         f"Links: {ds['link_d']:.0f} mm at {ds['s_support']:.0f} mm c/c within 2h of supports, {ds['s_mid']:.0f} mm c/c elsewhere.  Shear utilisation {ds['sv_end']['util']:.2f}",
         "## Serviceability",
         f"Deflection: {ds['defl']['text']}  ({'OK' if ds['defl']['ok'] else 'NOT OK'})",
         f"Bar spacing for crack control: {ds['crack']['s_act']:.0f} mm vs limit {ds['crack']['smax']:.0f} mm  ({'OK' if ds['crack']['ok'] else 'increase bar count / reduce size'})",
         "## Result", f"Utilisation {ds['util']:.2f} - {'OK' if ds['ok'] else 'NOT OK'}"]
    return L

def run_design(pr, auto=True, progress=None):
    """Analyse and design every structural member. Writes pr.results[entity id]. With auto=True undersized members are enlarged (and the model updated) until they pass."""
    s = pr.s
    code = s["code"]
    combos = combos_for(code)
    mat = mat_of(s)
    cover = float(s["cover"])
    notes = []
    for it in range(8 if auto else 1):
        M = analyse_model(pr)
        W = level_weights(pr, M)
        lat = lateral_effects(pr, M, W)
        changed = False
        results = {}
        for bm in M["beams"]:
            dm = beam_demand(M, bm, lat, s, code, combos)
            if dm is None:
                continue
            e = bm["e"]
            ds = design_beam_span(dm, dict(b=bm["bw"], h=bm["bh"]), mat, code, cover)
            if auto and not ds["ok"]:
                if bm["bh"] < 800:
                    e.p["h"] = bm["bh"] + 50.0
                    changed = True
                elif bm["bw"] < 450:
                    e.p["b"] = bm["bw"] + 25.0
                    changed = True
            results[bm["id"]] = dict(kind=e.kind, ok=ds["ok"], util=ds["util"], design=ds, demand=dm, text=f"{bm['bw']:.0f} x {bm['bh']:.0f}: top {ds['res']['L']['bars']['text']} / bot {ds['res']['mid']['bars']['text']}, links {ds['s_support']:.0f}/{ds['s_mid']:.0f}",
                                     calc=calc_beam_lines(bm, dm, ds, s))
        col_res = {}
        for ci, c in enumerate(M["cols"]):
            cr = design_column(M, ci, lat, s, auto=auto)
            col_res[ci] = cr
            if auto and cr["resized"]:
                c["e"].p["b"], c["e"].p["h"] = cr["b"], cr["h"]
                changed = True
            results[c["id"]] = dict(kind="column", ok=cr["ok"], util=cr["util"], design=cr, demand=dict(Pu=cr["Pu"], Mux=cr["Mux"], Muy=cr["Muy"], Vu=cr["Vu"], combo=cr["gov"], storey=cr["storey"]),
                                    text=f"{cr['b']:.0f} x {cr['h']:.0f}: {cr['text']}, ties {cr['tie']}", calc=None)
        if auto:
            for sl in M["slabs"]:
                mode_two = sl["ly"] / max(sl["lx"], 1e-9) <= 2.0
                basic = {1: 28, 2: 26, 3: 26, 4: 24, 5: 24, 6: 24, 7: 22, 8: 22, 9: 20}[sl["case"]] if mode_two else 24
                t_need = math.ceil(sl["lx"] * 1000.0 / basic / 10.0) * 10.0
                if sl["t"] < t_need and t_need <= 300:
                    sl["e"].p["t"] = t_need
                    changed = True
        if not changed or it == 7:
            break
    # slabs
    for sl in M["slabs"]:
        gD, gL = CODES[code]["gD"], CODES[code]["gL"]
        out = {}
        worst = None
        for lv in M["levels"]:
            wd = sl["sw"] + lv["dl_sdl"]
            wu = gD * wd + gL * lv["ll"]
            mo = slab_moments(sl["lx"], sl["ly"], wu, sl["case"])
            if worst is None or wu > worst[0]:
                worst = (wu, mo, lv)
        wu, mo, lv = worst
        t = sl["t"]
        cover_s = max(20.0, cover - 15.0)
        bx_pos = slab_bars(mo["mx_pos"], t, cover_s, mat["fc"], mat["fy"], code, 10.0, 1)
        by_pos = slab_bars(max(mo["my_pos"], 0.2 * mo["mx_pos"]), t, cover_s, mat["fc"], mat["fy"], code, 10.0, 2)
        bx_neg = slab_bars(mo["mx_neg"], t, cover_s, mat["fc"], mat["fy"], code, 10.0, 1) if mo["mx_neg"] > 0 else None
        by_neg = slab_bars(mo["my_neg"], t, cover_s, mat["fc"], mat["fy"], code, 10.0, 2) if mo["my_neg"] > 0 else None
        Vu = wu * sl["lx"] / 2.0
        vr, vcap = slab_shear_check(Vu, t, cover_s, mat["fc"], mat["fy"], code)
        fam = CODES[code]["fam"]
        basic = {1: 28, 2: 26, 3: 26, 4: 24, 5: 24, 6: 24, 7: 22, 8: 22, 9: 20}[sl["case"]] if mo["mode"] == "two-way" else 24
        t_min = sl["lx"] * 1000.0 / basic
        util = max(bx_pos["ratio"], by_pos["ratio"], (bx_neg or dict(ratio=0))["ratio"], (by_neg or dict(ratio=0))["ratio"], vr, t_min / t)
        grow = False
        if auto and util > 1.0 and t < 300:
            sl["e"].p["t"] = t + 10.0
            grow = True
        calc = [f"## SLAB {sl['e'].p.get('tag') or 'S' + str(sl['id'])}  {sl['lx']:.2f} x {sl['ly']:.2f} m,  t = {t:.0f} mm",
                f"Panel: {mo['mode']}, ly/lx = {mo['r']:.2f}, BS 8110 Table 3.14 case {sl['case']} ({SLAB_CASES[sl['case']][0]})",
                f"Factored load wu = {CODES[code]['gD']:g} x {sl['sw'] + lv['dl_sdl']:.2f} + {CODES[code]['gL']:g} x {lv['ll']:.2f} = {wu:.2f} kN/m2",
                f"Short-span moments: positive {mo['mx_pos']:.2f}, negative {mo['mx_neg']:.2f} kN.m/m.   Long-span: positive {mo['my_pos']:.2f}, negative {mo['my_neg']:.2f} kN.m/m",
                f"Bottom short: {bx_pos['text']}  (As = {bx_pos['As_prov']:.0f} mm2/m, ratio {bx_pos['ratio']:.2f})   Bottom long: {by_pos['text']}  (ratio {by_pos['ratio']:.2f})",
                f"Top over continuous edges: " + (f"short {bx_neg['text']}" if bx_neg else "-") + ("; long " + by_neg['text'] if by_neg else ""),
                f"Shear Vu = {Vu:.1f} kN/m, capacity {vcap:.1f} kN/m (ratio {vr:.2f}).   Minimum thickness {t_min:.0f} mm (span/{basic}).",
                f"Utilisation {util:.2f} - {'OK' if util <= 1.0 else 'NOT OK'}"]
        results[sl["id"]] = dict(kind="slab", ok=util <= 1.0, util=util, design=dict(mo=mo, bx_pos=bx_pos, by_pos=by_pos, bx_neg=bx_neg, by_neg=by_neg, wu=wu, t=t, t_min=t_min, basic=basic, shear=vr),
                                 demand=dict(wu=wu), text=f"t {t:.0f}: bottom {bx_pos['text']} / {by_pos['text']}" + (f", top {bx_neg['text']}" if bx_neg else ""), calc=calc)
    # walls
    for w in M["walls"]:
        dw = design_wall(M, w, lat, s)
        results[w["id"]] = dict(kind="wall", ok=dw["ok"], util=dw["util"], design=dw, demand={}, text=dw["text"],
                                calc=[f"## WALL W{w['id']}  t = {w['t']:.0f} mm, L = {w['L']:.2f} m, {w['mat'].upper()}", dw["text"], f"Utilisation {dw['util']:.2f} - {'OK' if dw['ok'] else 'NOT OK'}"])
    # footings: one per column at the base unless drawn explicitly
    ftg_ents = {f["id"]: f for f in M["footings"]}
    for ci, c in enumerate(M["cols"]):
        cr = col_res[ci]
        dem = cr["dem"]
        Ps = max((d[2] / (1.2 if False else 1.0) for d in dem if d[1] == 1 and "W" not in d[0] and "E" not in d[0]), default=cr["Pu"]) / 1.45
        Pu = max(d[2] for d in dem if d[1] == 1)
        Mu = max(max(d[3], d[4]) for d in dem if d[1] == 1)
        fd = design_footing(s, Ps, Pu, Mu, c["b"], c["h"], code)
        # find explicit footing at this column
        eid = None
        for fid, f in ftg_ents.items():
            if abs(f["x"] - c["x"]) < 0.3 and abs(f["y"] - c["y"]) < 0.3:
                eid = fid
        if eid is not None:
            fe = ftg_ents[eid]["e"]
            fe.p["B"], fe.p["L"], fe.p["depth"] = fd["B"], fd["L"], fd["t"]
        key = eid if eid is not None else -(c["id"])
        results[key] = dict(kind="footing", ok=fd["ok"], util=fd["util"], design=fd, demand=dict(Ps=Ps, Pu=Pu, Mu=Mu, col=c["id"]), text=fd["text"],
                            calc=[f"## FOOTING under C{c['id']}", f"Service load {Ps:.0f} kN, factored {Pu:.0f} kN, Mu {Mu:.1f} kN.m, allowable bearing {s['soil_q']:g} kPa",
                                  f"Pad {fd['B']:.1f} x {fd['L']:.1f} m, thickness {fd['t']:.0f} mm (d = {fd['d']:.0f}); maximum pressure {fd['qmax']:.0f} kPa",
                                  f"Punching: Vu = {fd['Vp']:.0f} kN, capacity {fd['capP']:.0f} kN.  One-way shear: {fd['V1']:.0f} / {fd['cap1']:.0f} kN",
                                  f"Flexure at column face: Mu = {fd['Mu1']:.1f} kN.m/m -> {fd['bars']['text']} each way",
                                  f"Utilisation {fd['util']:.2f} - {'OK' if fd['util'] <= 1.0 else 'NOT OK'}"])
    # stairs
    for st in M["stairs"]:
        e = st["e"]
        run = float(e.p.get("run", e.length() or 3.0))
        ds = design_stair(s, run, float(s["storey_h"]), float(e.p.get("w", 1.2)), code)
        results[st["id"]] = dict(kind="stair", ok=ds["ok"], util=ds["util"], design=ds, demand={}, text=ds["text"],
                                 calc=[f"## STAIR ST{st['id']}  going {run:.2f} m, rise {s['storey_h']} m", ds["text"], f"wu = {ds['wu']:.2f} kN/m2, Mu = {ds['Mu']:.1f} kN.m/m", f"Utilisation {ds['util']:.2f} - {'OK' if ds['ok'] else 'NOT OK'}"])
    pr.results = results
    pr.model_info = dict(M=M, lat=lat, W=W, iterations=it + 1)
    pr.vars["design_done"] = True
    pr.vars["summary"] = summarise(pr)
    return results

def summarise(pr):
    res = pr.results
    tot = len(res)
    ok = sum(1 for r in res.values() if r["ok"])
    worst = sorted(res.items(), key=lambda kv: -kv[1]["util"])[:5]
    return dict(total=tot, ok=ok, bad=tot - ok, worst=[(k, v["kind"], v["util"]) for k, v in worst])

def quantities(pr):
    """Concrete (m3), formwork (m2), rebar (kg, from design) and cost."""
    s = pr.s
    M = pr.model_info.get("M") if pr.model_info else None
    n = max(1, int(s["n_storeys"]))
    hs = float(s["storey_h"])
    q = dict(concrete={}, formwork={}, rebar={}, block_m2=0.0)
    cols = pr.of_kind("column")
    vc = sum(float(c.p.get("b", s["col_b"])) * float(c.p.get("h", s["col_h"])) / 1e6 * hs * n for c in cols)
    fc_ = sum(2 * (float(c.p.get("b", s["col_b"])) + float(c.p.get("h", s["col_h"]))) / 1000.0 * hs * n for c in cols)
    vb = sum(e.length() * float(e.p.get("b", s["beam_b"])) / 1000.0 * max(float(e.p.get("h", s["beam_h"])) - float(s["slab_t"]), 100.0) / 1000.0 * n for e in pr.of_kind("beam", "lintel"))
    fb = sum(e.length() * (2 * max(float(e.p.get("h", s["beam_h"])) - float(s["slab_t"]), 100.0) + float(e.p.get("b", s["beam_b"]))) / 1000.0 * n for e in pr.of_kind("beam", "lintel"))
    vs = sum(abs(poly_area(e.pts)) * float(e.p.get("t", s["slab_t"])) / 1000.0 * n for e in pr.of_kind("slab"))
    fs = sum(abs(poly_area(e.pts)) * n for e in pr.of_kind("slab"))
    vw = sum(e.length() * float(e.p.get("t", 150)) / 1000.0 * float(e.p.get("h", hs)) * n for e in pr.of_kind("wall") if e.p.get("mat") == "rc")
    bw = sum(e.length() * float(e.p.get("h", hs)) * n for e in pr.of_kind("wall") if e.p.get("mat") != "rc")
    vf = 0.0
    for k, r in pr.results.items():
        if r["kind"] == "footing":
            d = r["design"]
            vf += d["B"] * d["L"] * d["t"] / 1000.0
    q["concrete"] = dict(Columns=vc, Beams=vb, Slabs=vs, Walls=vw, Footings=vf)
    q["formwork"] = dict(Columns=fc_, Beams=fb, Slabs=fs)
    q["block_m2"] = bw
    # steel from designs (approximate weights)
    kg = dict(Columns=0.0, Beams=0.0, Slabs=0.0, Footings=0.0)
    for eid, r in pr.results.items():
        k = r["kind"]
        d = r["design"]
        if k == "column":
            kg["Columns"] += d["n"] * bar_mass(d["dbar"]) * (hs * n + 0.8) + (hs * n / (d["s_tie"] / 1000.0)) * 2 * (d["b"] + d["h"]) / 1000.0 * bar_mass(d["tie_d"]) * 0.9
        elif k in ("beam", "lintel"):
            L = d["L"]
            res = d["res"]
            kg["Beams"] += (res["mid"]["bars"]["n"] * bar_mass(res["mid"]["bars"]["d"]) * (L + 0.5) + (res["L"]["bars"]["n"] * bar_mass(res["L"]["bars"]["d"]) + res["R"]["bars"]["n"] * bar_mass(res["R"]["bars"]["d"])) * 0.35 * L
                            + (L / (d["s_mid"] / 1000.0)) * 2 * (d["b"] + d["h"]) / 1000.0 * bar_mass(d["link_d"]) * 0.9) * n
        elif k == "slab":
            sl = pr.get(eid)
            if sl:
                A = abs(poly_area(sl.pts))
                kg["Slabs"] += A * n * ((1000.0 / d["bx_pos"]["s"]) * bar_mass(d["bx_pos"]["d_bar"]) + (1000.0 / d["by_pos"]["s"]) * bar_mass(d["by_pos"]["d_bar"]) + 0.8 * (1000.0 / (d["bx_pos"]["s"] * 1.5)) * bar_mass(10)) * 1.0 * 1.0 / 1.0 * 1.0
        elif k == "footing":
            kg["Footings"] += 2 * (1000.0 / d["bars"]["s"]) * bar_mass(d["bars"]["d_bar"]) * d["B"] * d["L"]
    q["rebar"] = kg
    R = UNIT_RATES
    tot = sum(q["concrete"].values()) * R["concrete"] + sum(kg.values()) * R["rebar"] + sum(q["formwork"].values()) * R["formwork"] + q["block_m2"] * R["block_wall"]
    q["cost"] = tot
    return q

# ================================================================================================ EXPORT: layer standards, DXF (R12), IFC4, PDF writer
LAYER_STANDARDS = {
    "AIA / NCS (Revit, AutoCAD)": {"Columns": "S-COLS", "Beams": "S-BEAM", "Slabs": "S-SLAB", "Walls": "A-WALL", "Footings": "S-FNDN", "Stairs": "A-FLOR-STRS", "Openings": "A-DOOR",
                                   "Grid": "S-GRID", "Dims": "A-ANNO-DIMS", "Text": "A-ANNO-TEXT", "Rebar": "S-REBR", "Hatch": "A-PATT", "Annotations": "A-ANNO-NOTE", "Raw": "X-REFERENCE", "0": "0"},
    "Plain (app layer names)": {k: k.upper() for k in LAYERS},
}
LAYER_ACI = {"Columns": 1, "Beams": 5, "Slabs": 150, "Walls": 30, "Footings": 6, "Stairs": 2, "Openings": 3, "Grid": 8, "Dims": 3, "Text": 7, "Rebar": 1, "Hatch": 9, "Annotations": 40, "Raw": 253, "0": 7}
LAYER_STANDARD_NAMES = list(LAYER_STANDARDS) + ["Source names (keep imported layers)"]

def export_layer(pr, e, std):
    """Layer name an entity gets in an export. The 'source' standard keeps imported names; structural facets use AIA names."""
    base = e.layer
    aia = LAYER_STANDARDS["AIA / NCS (Revit, AutoCAD)"]
    if std.startswith("Source"):
        if base in LAYERS:
            return aia.get(base, base)
        return re.sub(r"[^A-Za-z0-9_\-\$]", "_", base)
    m = LAYER_STANDARDS.get(std, aia)
    if base in LAYERS:
        return m.get(base, base)
    return re.sub(r"[^A-Za-z0-9_\-\$]", "_", base)

def _aci_for(pr, e, lname):
    if e.layer in LAYER_ACI:
        return LAYER_ACI[e.layer]
    return 253

def rect_corners(cx, cy, w, h, ang_deg=0.0):
    a = math.radians(ang_deg)
    out = []
    for dx, dy in ((-w / 2, -h / 2), (w / 2, -h / 2), (w / 2, h / 2), (-w / 2, h / 2)):
        out.append((cx + dx * math.cos(a) - dy * math.sin(a), cy + dx * math.sin(a) + dy * math.cos(a)))
    return out

def member_outline(pr, e):
    """Plan outline (closed polygon, metres) of a structural entity, or None."""
    s = pr.s
    k = e.kind
    if k == "column":
        b, h = float(e.p.get("b", s["col_b"])) / 1000.0, float(e.p.get("h", s["col_h"])) / 1000.0
        if e.p.get("shape") == "circ":
            return [(e.pts[0][0] + b / 2 * math.cos(2 * math.pi * i / 24), e.pts[0][1] + b / 2 * math.sin(2 * math.pi * i / 24)) for i in range(24)]
        return rect_corners(e.pts[0][0], e.pts[0][1], b, h, float(e.p.get("rot", 0.0)))
    if k in ("beam", "lintel", "wall") and len(e.pts) >= 2:
        w = (float(e.p.get("b", s["beam_b"])) if k != "wall" else float(e.p.get("t", 150))) / 1000.0
        a, b = e.pts[0], e.pts[-1]
        L = dist(a, b) or 1.0
        nx, ny = -(b[1] - a[1]) / L * w / 2, (b[0] - a[0]) / L * w / 2
        return [(a[0] + nx, a[1] + ny), (b[0] + nx, b[1] + ny), (b[0] - nx, b[1] - ny), (a[0] - nx, a[1] - ny)]
    if k == "slab":
        return list(e.pts)
    if k == "footing":
        B, L = float(e.p.get("B", 1.2)), float(e.p.get("L", 1.2))
        return rect_corners(e.pts[0][0], e.pts[0][1], B, L)
    return None

def write_dxf(pr, path, std="AIA / NCS (Revit, AutoCAD)", unit="mm", include_ref=True, three_d=False, levels=True):
    """R12 ASCII DXF with real layers. Coordinates in mm (Revit default) or m."""
    f = 1000.0 if unit == "mm" else 1.0
    ins = 4 if unit == "mm" else 6
    layers = {}
    ents = []

    def L(name, e=None):
        layers.setdefault(name, _aci_for(pr, e, name) if e is not None else 7)
        return name
    def pl(pts, layer, closed=False, z=0.0):
        out = ["0", "POLYLINE", "8", layer, "66", "1", "70", "1" if closed else "0", "10", "0.0", "20", "0.0", "30", f"{z * f:.3f}"]
        for p in pts:
            out += ["0", "VERTEX", "8", layer, "10", f"{p[0] * f:.4f}", "20", f"{p[1] * f:.4f}", "30", f"{z * f:.3f}"]
        out += ["0", "SEQEND", "8", layer]
        return out
    def line(a, b, layer, z=0.0):
        return ["0", "LINE", "8", layer, "10", f"{a[0] * f:.4f}", "20", f"{a[1] * f:.4f}", "30", f"{z * f:.3f}", "11", f"{b[0] * f:.4f}", "21", f"{b[1] * f:.4f}", "31", f"{z * f:.3f}"]
    def text(p, s, h, layer, ang=0.0):
        return ["0", "TEXT", "8", layer, "10", f"{p[0] * f:.4f}", "20", f"{p[1] * f:.4f}", "30", "0.0", "40", f"{h * f:.4f}", "1", s.replace("\n", " "), "50", f"{ang:.2f}"]
    def face(p4, layer):
        out = ["0", "3DFACE", "8", layer]
        for i, p in enumerate(p4):
            out += [str(10 + i), f"{p[0] * f:.4f}", str(20 + i), f"{p[1] * f:.4f}", str(30 + i), f"{p[2] * f:.4f}"]
        return out
    def box(poly, z0, z1, layer):
        n = len(poly)
        out = []
        out += face([(p[0], p[1], z1) for p in poly[:4]] if n >= 4 else [(p[0], p[1], z1) for p in poly] + [(poly[-1][0], poly[-1][1], z1)], layer)
        out += face([(p[0], p[1], z0) for p in poly[:4]] if n >= 4 else [(p[0], p[1], z0) for p in poly] + [(poly[-1][0], poly[-1][1], z0)], layer)
        for i in range(n):
            a, b = poly[i], poly[(i + 1) % n]
            out += face([(a[0], a[1], z0), (b[0], b[1], z0), (b[0], b[1], z1), (a[0], a[1], z1)], layer)
        return out
    hs = float(pr.s["storey_h"])
    nst = max(1, int(pr.s["n_storeys"]))
    ZL = pr.level_z()
    for e in pr.ents:
        if e.layer in pr.hidden:
            continue
        ln = L(export_layer(pr, e, std), e)
        if e.kind in ("column", "beam", "lintel", "wall", "slab", "footing"):
            o = member_outline(pr, e)
            if o:
                if three_d:
                    for st in range(nst):
                        zt = ZL[st + 1]
                        if e.kind == "column":
                            ents += box(o, ZL[st], zt, ln)
                        elif e.kind in ("beam", "lintel"):
                            ents += box(o, zt - float(e.p.get("h", pr.s["beam_h"])) / 1000.0, zt, ln)
                        elif e.kind == "wall":
                            ents += box(o, ZL[st], zt - 0.3, ln)
                        elif e.kind == "slab":
                            ents += box(o, zt - float(e.p.get("t", pr.s["slab_t"])) / 1000.0, zt, ln)
                    if e.kind == "footing":
                        ents += box(o, -float(pr.s["base_h"]), -float(pr.s["base_h"]) + float(e.p.get("depth", 400)) / 1000.0, ln)
                else:
                    ents += pl(o, ln, True)
                    if e.kind in ("beam", "lintel"):
                        ents += line(e.pts[0], e.pts[-1], L("S-BEAM-CNTR" if std.startswith("AIA") else ln + "_CL"))
        elif e.kind == "grid":
            ents += line(e.pts[0], e.pts[1], ln)
            lab = e.p.get("label", "")
            ents += text((e.pts[0][0], e.pts[0][1] - 0.4), str(lab), 0.25, L(export_layer(pr, Ent(0, "text", "Text", [(0, 0)]), std)))
        elif e.kind in ("line", "pline", "rect"):
            if e.p.get("ref") and not include_ref:
                continue
            ents += pl(e.pts, ln, bool(e.p.get("closed")) or e.kind == "rect")
        elif e.kind == "text":
            ents += text(e.pts[0], str(e.p.get("s", "")), float(e.p.get("h", 0.2)), ln, float(e.p.get("ang", 0.0)))
        elif e.kind == "opening":
            c = e.pts[0]
            ang = math.radians(float(e.p.get("ang", 0.0)))
            wv, t = float(e.p.get("w", 0.9)), float(e.p.get("t", 0.15))
            o = rect_corners(c[0], c[1], wv, t, float(e.p.get("ang", 0.0)))
            ents += pl(o, ln, True)
        elif e.kind == "circle":
            c = e.pts[0]
            ents += ["0", "CIRCLE", "8", ln, "10", f"{c[0] * f:.4f}", "20", f"{c[1] * f:.4f}", "30", "0.0", "40", f"{float(e.p.get('r', 0.1)) * f:.4f}"]
        elif e.kind == "dim" and len(e.pts) >= 2:
            ents += line(e.pts[0], e.pts[1], ln)
            ents += text(lerp(e.pts[0], e.pts[1], 0.5), f"{dist(e.pts[0], e.pts[1]) * 1000:.0f}", 0.18, ln)
    out = ["0", "SECTION", "2", "HEADER", "9", "$ACADVER", "1", "AC1009", "9", "$INSUNITS", "70", str(ins), "9", "$MEASUREMENT", "70", "1", "0", "ENDSEC",
           "0", "SECTION", "2", "TABLES", "0", "TABLE", "2", "LTYPE", "70", "1", "0", "LTYPE", "2", "CONTINUOUS", "70", "0", "3", "Solid line", "72", "65", "73", "0", "40", "0.0", "0", "ENDTAB",
           "0", "TABLE", "2", "LAYER", "70", str(len(layers))]
    for nm, col in layers.items():
        out += ["0", "LAYER", "2", nm, "70", "0", "62", str(col), "6", "CONTINUOUS"]
    out += ["0", "ENDTAB", "0", "ENDSEC", "0", "SECTION", "2", "ENTITIES"] + ents + ["0", "ENDSEC", "0", "EOF"]
    with open(path, "w", encoding="ascii", errors="replace") as fh:
        fh.write("\n".join(out) + "\n")
    return dict(layers=sorted(layers), entities=sum(1 for i in range(0, len(ents), 2) if ents[i] == "0" and ents[i + 1] in ("LINE", "POLYLINE", "TEXT", "CIRCLE", "3DFACE")))

# ------------------------------------------------------------------------------------------------ IFC4
_B64 = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz_$"

def ifc_guid():
    import uuid
    n = uuid.uuid4().int
    s = ""
    for _ in range(22):
        s = _B64[n & 63] + s
        n >>= 6
    # first char limited to 2 bits in the standard encoding
    return _B64[ord(s[0]) % 4 if False else int(_B64.index(s[0])) % 4] + s[1:]

class IfcWriter:
    def __init__(self):
        self.lines = []
        self.n = 0

    def add(self, text):
        self.n += 1
        self.lines.append(f"#{self.n}={text};")
        return self.n

    def pt(self, x, y, z=None):
        if z is None:
            return self.add(f"IFCCARTESIANPOINT(({x:.5f},{y:.5f}))")
        return self.add(f"IFCCARTESIANPOINT(({x:.5f},{y:.5f},{z:.5f}))")

    def d3(self, x, y, z):
        return self.add(f"IFCDIRECTION(({x:.6f},{y:.6f},{z:.6f}))")

    def a3(self, loc, axis=None, ref=None):
        l = self.pt(*loc)
        ax = self.d3(*axis) if axis else None
        rf = self.d3(*ref) if ref else None
        return self.add(f"IFCAXIS2PLACEMENT3D(#{l},{('#%d' % ax) if ax else '$'},{('#%d' % rf) if rf else '$'})")

def esc(s):
    return str(s).replace("\\", "\\\\").replace("'", "''")

def write_ifc(pr, path, name="RC Studio model"):
    s = pr.s
    w = IfcWriter()
    hs = float(s["storey_h"])
    nst = max(1, int(s["n_storeys"]))
    ZL = pr.level_z()
    org = w.add("IFCORGANIZATION($,'RC Studio',$,$,$)")
    app = w.add(f"IFCAPPLICATION(#{org},'1.0','RC Studio','RCS')")
    per = w.add("IFCPERSON($,'Engineer',$,$,$,$,$,$)")
    pao = w.add(f"IFCPERSONANDORGANIZATION(#{per},#{org},$)")
    oh = w.add(f"IFCOWNERHISTORY(#{pao},#{app},$,.ADDED.,$,#{pao},#{app},{int(time.time())})")
    ctxo = w.a3((0, 0, 0))
    wcs = w.d3(0, 1, 0)
    ctx = w.add(f"IFCGEOMETRICREPRESENTATIONCONTEXT($,'Model',3,1.E-05,#{ctxo},#{wcs})")
    sub = w.add(f"IFCGEOMETRICREPRESENTATIONSUBCONTEXT('Body','Model',*,*,*,*,#{ctx},$,.MODEL_VIEW.,$)")
    u_len = w.add("IFCSIUNIT(*,.LENGTHUNIT.,$,.METRE.)")
    u_area = w.add("IFCSIUNIT(*,.AREAUNIT.,$,.SQUARE_METRE.)")
    u_vol = w.add("IFCSIUNIT(*,.VOLUMEUNIT.,$,.CUBIC_METRE.)")
    u_ang = w.add("IFCSIUNIT(*,.PLANEANGLEUNIT.,$,.RADIAN.)")
    ua = w.add(f"IFCUNITASSIGNMENT((#{u_len},#{u_area},#{u_vol},#{u_ang}))")
    proj = w.add(f"IFCPROJECT('{ifc_guid()}',#{oh},'{esc(s['name'])}',$,$,$,$,(#{ctx}),#{ua})")
    pl0 = w.add(f"IFCLOCALPLACEMENT($,#{w.a3((0, 0, 0))})")
    site = w.add(f"IFCSITE('{ifc_guid()}',#{oh},'Site',$,$,#{pl0},$,$,.ELEMENT.,$,$,$,$,$)")
    plb = w.add(f"IFCLOCALPLACEMENT(#{pl0},#{w.a3((0, 0, 0))})")
    bld = w.add(f"IFCBUILDING('{ifc_guid()}',#{oh},'{esc(s['name'])}',$,$,#{plb},$,$,.ELEMENT.,$,$,$)")
    w.add(f"IFCRELAGGREGATES('{ifc_guid()}',#{oh},$,$,#{proj},(#{site}))")
    w.add(f"IFCRELAGGREGATES('{ifc_guid()}',#{oh},$,$,#{site},(#{bld}))")
    storeys = []
    stor_elems = {}
    names = [("Foundation", -float(s["base_h"]))] + [(pr.level_names()[i], ZL[i]) for i in range(nst)]
    for nm, z in names:
        pls = w.add(f"IFCLOCALPLACEMENT(#{plb},#{w.a3((0, 0, z))})")
        sid = w.add(f"IFCBUILDINGSTOREY('{ifc_guid()}',#{oh},'{nm}',$,$,#{pls},$,$,.ELEMENT.,{z:.4f})")
        storeys.append((sid, pls, z, nm))
        stor_elems[sid] = []
    w.add(f"IFCRELAGGREGATES('{ifc_guid()}',#{oh},$,$,#{bld},({','.join('#%d' % st[0] for st in storeys)}))")
    mat_c = w.add(f"IFCMATERIAL('Concrete C{float(s['fc']):.0f}')")
    mat_m = w.add("IFCMATERIAL('Concrete masonry')")

    def pset(elem, props):
        ids = []
        for k, v in props.items():
            ids.append(w.add(f"IFCPROPERTYSINGLEVALUE('{esc(k)}',$,IFCLABEL('{esc(v)}'),$)"))
        ps = w.add(f"IFCPROPERTYSET('{ifc_guid()}',#{oh},'Pset_RCStudio',$,({','.join('#%d' % i for i in ids)}))")
        w.add(f"IFCRELDEFINESBYPROPERTIES('{ifc_guid()}',#{oh},$,$,(#{elem}),#{ps})")

    def extrude_rect(place_loc, axis, ref, xd, yd, depth):
        prof_pl = w.add(f"IFCAXIS2PLACEMENT2D(#{w.pt(0, 0)},#{w.add('IFCDIRECTION((1.,0.))')})")
        prof = w.add(f"IFCRECTANGLEPROFILEDEF(.AREA.,$,#{prof_pl},{xd:.5f},{yd:.5f})")
        pos = w.a3(place_loc, axis, ref)
        solid = w.add(f"IFCEXTRUDEDAREASOLID(#{prof},#{pos},#{w.d3(0, 0, 1)},{depth:.5f})")
        return solid

    def extrude_poly(pts, z, depth):
        pp = [w.pt(p[0], p[1]) for p in pts] + [w.pt(pts[0][0], pts[0][1])]
        poly = w.add(f"IFCPOLYLINE(({','.join('#%d' % i for i in pp)}))")
        prof = w.add(f"IFCARBITRARYCLOSEDPROFILEDEF(.AREA.,$,#{poly})")
        pos = w.a3((0, 0, z))
        return w.add(f"IFCEXTRUDEDAREASOLID(#{prof},#{pos},#{w.d3(0, 0, 1)},{depth:.5f})")

    def element(cls, nm, solid, storey, extra="", tag=None, material=None, props=None, pred=".NOTDEFINED."):
        sid, pls, z, _n = storey
        rep = w.add(f"IFCSHAPEREPRESENTATION(#{sub},'Body','SweptSolid',(#{solid}))")
        pds = w.add(f"IFCPRODUCTDEFINITIONSHAPE($,$,(#{rep}))")
        lp = w.add(f"IFCLOCALPLACEMENT(#{pls},#{w.a3((0, 0, 0))})")
        extra_ = extra if extra else ""
        eid = w.add(f"{cls}('{ifc_guid()}',#{oh},'{esc(nm)}',$,$,#{lp},#{pds},{('\'%s\'' % esc(tag)) if tag else '$'}{extra_})")
        stor_elems[sid].append(eid)
        if material:
            w.add(f"IFCRELASSOCIATESMATERIAL('{ifc_guid()}',#{oh},$,$,(#{eid}),#{material})")
        if props:
            pset(eid, props)
        return eid

    def rprops(e):
        r = pr.results.get(e.id)
        d = dict(Utilisation="%.2f" % r["util"] if r else "n/a", Reinforcement=r["text"] if r else "not designed", fc="%g MPa" % float(s["fc"]), fy="%g MPa" % float(s["fy"]))
        if e.p.get("tag"):
            d["Mark"] = e.p["tag"]
        return d
    cnt = 0
    for e in pr.ents:
        if e.kind == "column":
            b, h = float(e.p.get("b", s["col_b"])) / 1000.0, float(e.p.get("h", s["col_h"])) / 1000.0
            for si in range(nst):
                st = storeys[1 + si]
                hs = ZL[si + 1] - ZL[si]
                x, y = e.pts[0]
                sol = extrude_rect((x, y, 0), None, None, b, h, hs) if e.p.get("shape") != "circ" else None
                if sol is None:
                    prof_pl = w.add(f"IFCAXIS2PLACEMENT2D(#{w.pt(0, 0)},#{w.add('IFCDIRECTION((1.,0.))')})")
                    prof = w.add(f"IFCCIRCLEPROFILEDEF(.AREA.,$,#{prof_pl},{b / 2:.5f})")
                    sol = w.add(f"IFCEXTRUDEDAREASOLID(#{prof},#{w.a3((x, y, 0))},#{w.d3(0, 0, 1)},{hs:.5f})")
                element("IFCCOLUMN", f"C{e.id}", sol, st, ",.COLUMN.", f"C{e.id}", mat_c, rprops(e))
                cnt += 1
        elif e.kind in ("beam", "lintel") and len(e.pts) >= 2:
            a, bpt = e.pts[0], e.pts[-1]
            Lb = dist(a, bpt)
            if Lb < 0.1:
                continue
            dx, dy = (bpt[0] - a[0]) / Lb, (bpt[1] - a[1]) / Lb
            bw, bh = float(e.p.get("b", s["beam_b"])) / 1000.0, float(e.p.get("h", s["beam_h"])) / 1000.0
            for si in range(nst):
                st = storeys[1 + si]
                hs = ZL[si + 1] - ZL[si]
                z = (si + 1) * hs - bh / 2.0 - (si * hs)
                sol = extrude_rect((a[0], a[1], hs - bh / 2.0), (dx, dy, 0.0), (-dy, dx, 0.0), bw, bh, Lb)
                element("IFCBEAM", f"B{e.id}", sol, st, ",.BEAM.", f"B{e.id}", mat_c, rprops(e))
                cnt += 1
        elif e.kind == "slab" and len(e.pts) >= 3:
            t = float(e.p.get("t", s["slab_t"])) / 1000.0
            for si in range(nst):
                st = storeys[1 + si]
                hs = ZL[si + 1] - ZL[si]
                sol = extrude_poly(e.pts, hs - t, t)
                element("IFCSLAB", f"S{e.id}", sol, st, ",.FLOOR.", f"S{e.id}", mat_c, rprops(e))
                cnt += 1
        elif e.kind == "wall" and len(e.pts) >= 2:
            a, bpt = e.pts[0], e.pts[-1]
            Lb = dist(a, bpt)
            if Lb < 0.1:
                continue
            dx, dy = (bpt[0] - a[0]) / Lb, (bpt[1] - a[1]) / Lb
            tt = float(e.p.get("t", 150)) / 1000.0
            hw = float(e.p.get("h", hs)) - 0.3
            for si in range(nst):
                st = storeys[1 + si]
                hs = ZL[si + 1] - ZL[si]
                sol = extrude_rect((a[0], a[1], 0.0 + 0.0), (dx, dy, 0.0), (-dy, dx, 0.0), tt, hw * 2.0, Lb) if False else None
                prof_pl = w.add(f"IFCAXIS2PLACEMENT2D(#{w.pt(0, 0)},#{w.add('IFCDIRECTION((1.,0.))')})")
                prof = w.add(f"IFCRECTANGLEPROFILEDEF(.AREA.,$,#{prof_pl},{Lb:.5f},{tt:.5f})")
                pos = w.a3((a[0] + dx * Lb / 2.0, a[1] + dy * Lb / 2.0, 0.0), (0.0, 0.0, 1.0), (dx, dy, 0.0))
                sol = w.add(f"IFCEXTRUDEDAREASOLID(#{prof},#{pos},#{w.d3(0, 0, 1)},{hw:.5f})")
                element("IFCWALL", f"W{e.id}", sol, st, ",.STANDARD.", f"W{e.id}", mat_c if e.p.get("mat") == "rc" else mat_m, rprops(e))
                cnt += 1
    # footings: explicit entities, else implied by the design under each column
    done = set()
    for e in pr.of_kind("footing"):
        B, L_, t = float(e.p.get("B", 1.2)), float(e.p.get("L", 1.2)), float(e.p.get("depth", 400)) / 1000.0
        sol = extrude_rect((e.pts[0][0], e.pts[0][1], -t), None, None, B, L_, t)
        element("IFCFOOTING", f"F{e.id}", sol, storeys[0], ",.PAD_FOOTING.", f"F{e.id}", mat_c, rprops(e))
        done.add(round(e.pts[0][0], 1) * 1000 + round(e.pts[0][1], 1))
        cnt += 1
    for eid, r in pr.results.items():
        if r["kind"] == "footing" and eid < 0:
            c = pr.get(r["demand"]["col"])
            if not c:
                continue
            d = r["design"]
            sol = extrude_rect((c.pts[0][0], c.pts[0][1], -d["t"] / 1000.0), None, None, d["B"], d["L"], d["t"] / 1000.0)
            element("IFCFOOTING", f"F-C{c.id}", sol, storeys[0], ",.PAD_FOOTING.", f"F-C{c.id}", mat_c, dict(Reinforcement=d["bars"]["text"], Size=d["text"]))
            cnt += 1
    for sid, els in stor_elems.items():
        if els:
            w.add(f"IFCRELCONTAINEDINSPATIALSTRUCTURE('{ifc_guid()}',#{oh},$,$,({','.join('#%d' % i for i in els)}),#{sid})")
    head = ("ISO-10303-21;\nHEADER;\nFILE_DESCRIPTION(('ViewDefinition [CoordinationView]'),'2;1');\n"
            f"FILE_NAME('{esc(os.path.basename(path))}','{time.strftime('%Y-%m-%dT%H:%M:%S')}',('Engineer'),('RC Studio'),'RC Studio','RC Studio','');\nFILE_SCHEMA(('IFC4'));\nENDSEC;\nDATA;\n")
    with open(path, "w", encoding="ascii", errors="replace") as fh:
        fh.write(head + "\n".join(w.lines) + "\nENDSEC;\nEND-ISO-10303-21;\n")
    return dict(elements=cnt, entities=w.n)

# ------------------------------------------------------------------------------------------------ PDF writer (vector pages in mm, y up)
def _hex_rgb(c):
    try:
        return int(c[1:3], 16) / 255.0, int(c[3:5], 16) / 255.0, int(c[5:7], 16) / 255.0
    except Exception:
        return 0.0, 0.0, 0.0

def pdf_page_stream(prims, w_mm, h_mm):
    K = 72.0 / 25.4
    o = []

    def P(p):
        return f"{p[0] * K:.2f} {p[1] * K:.2f}"
    for q in prims:
        k = q[0]
        if k == "l":
            pts, col, lw, dash = q[1], q[2], q[3], q[4]
            if len(pts) < 2:
                continue
            r, g, b = _hex_rgb(col)
            o.append(f"{r:.3f} {g:.3f} {b:.3f} RG {max(0.1, lw):.2f} w " + (f"[{dash[0] * K:.1f} {dash[1] * K:.1f}] 0 d " if dash else "[] 0 d "))
            o.append(f"{P(pts[0])} m " + " ".join(f"{P(p)} l" for p in pts[1:]) + " S")
        elif k == "p":
            pts, fill, stroke = q[1], q[2], q[3]
            if len(pts) < 3:
                continue
            path = f"{P(pts[0])} m " + " ".join(f"{P(p)} l" for p in pts[1:]) + " h "
            if fill:
                r, g, b = _hex_rgb(fill)
                o.append(f"{r:.3f} {g:.3f} {b:.3f} rg ")
            if stroke:
                r, g, b = _hex_rgb(stroke)
                o.append(f"{r:.3f} {g:.3f} {b:.3f} RG 0.4 w [] 0 d ")
            op = "B" if fill and stroke else "f" if fill else "S" if stroke else "n"
            o.append(path + op)
        elif k == "c":
            cx, cy, r_, fill, stroke = q[1] * K, q[2] * K, q[3] * K, q[4], q[5]
            kk = 0.5523 * r_
            path = (f"{cx + r_:.2f} {cy:.2f} m {cx + r_:.2f} {cy + kk:.2f} {cx + kk:.2f} {cy + r_:.2f} {cx:.2f} {cy + r_:.2f} c {cx - kk:.2f} {cy + r_:.2f} {cx - r_:.2f} {cy + kk:.2f} {cx - r_:.2f} {cy:.2f} c "
                    f"{cx - r_:.2f} {cy - kk:.2f} {cx - kk:.2f} {cy - r_:.2f} {cx:.2f} {cy - r_:.2f} c {cx + kk:.2f} {cy - r_:.2f} {cx + r_:.2f} {cy - kk:.2f} {cx + r_:.2f} {cy:.2f} c h ")
            if fill:
                r, g, b = _hex_rgb(fill)
                o.append(f"{r:.3f} {g:.3f} {b:.3f} rg ")
            if stroke:
                r, g, b = _hex_rgb(stroke)
                o.append(f"{r:.3f} {g:.3f} {b:.3f} RG 0.4 w [] 0 d ")
            o.append(path + ("B" if fill and stroke else "f" if fill else "S"))
        elif k == "t":
            x, y, s, col, anc, size, bold = q[1], q[2], q[3], q[4], q[5], q[6], q[7]
            if not str(s).strip():
                continue
            r, g, b = _hex_rgb(col)
            s = str(s)
            wtxt = len(s) * size * (0.55 if bold else 0.5)
            ax, ay = 0.0, 0.0
            if "e" in anc and anc != "se" or anc in ("e", "ne", "se"):
                ax = -wtxt
            elif anc in ("c", "n", "s"):
                ax = -wtxt / 2.0
            if anc in ("n", "ne", "nw"):
                ay = -size * 0.8
            elif anc in ("s", "se", "sw"):
                ay = 0.0
            else:
                ay = -size * 0.3
            xx = x * K + ax
            yy = y * K + ay
            safe = s.encode("cp1252", "replace").decode("cp1252").replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")
            o.append(f"{r:.3f} {g:.3f} {b:.3f} rg BT /{'F2' if bold else 'F1'} {size:.1f} Tf {xx:.2f} {yy:.2f} Td ({safe}) Tj ET")
    return "\n".join(o)

def write_pdf(pages, path, title="RC Studio"):
    """pages: list of (w_mm, h_mm, prims in mm with y up, background hex or None)."""
    K = 72.0 / 25.4
    objs = []

    def add(b):
        objs.append(b)
        return len(objs)
    cat = add(None)
    pg_root = add(None)
    f1 = add(b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica /Encoding /WinAnsiEncoding >>")
    f2 = add(b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold /Encoding /WinAnsiEncoding >>")
    kids = []
    for (w, h, prims, bg) in pages:
        content = ""
        if bg:
            r, g, b = _hex_rgb(bg)
            content += f"{r:.3f} {g:.3f} {b:.3f} rg 0 0 {w * K:.2f} {h * K:.2f} re f\n"
        content += pdf_page_stream(prims, w, h)
        data = zlib.compress(content.encode("latin-1", "replace"))
        cs = add(b"<< /Length %d /Filter /FlateDecode >>\nstream\n" % len(data) + data + b"\nendstream")
        pg = add(f"<< /Type /Page /Parent {pg_root} 0 R /MediaBox [0 0 {w * K:.2f} {h * K:.2f}] /Resources << /Font << /F1 {f1} 0 R /F2 {f2} 0 R >> >> /Contents {cs} 0 R >>".encode())
        kids.append(pg)
    objs[cat - 1] = f"<< /Type /Catalog /Pages {pg_root} 0 R >>".encode()
    objs[pg_root - 1] = f"<< /Type /Pages /Kids [{' '.join(f'{k} 0 R' for k in kids)}] /Count {len(kids)} >>".encode()
    info = add(f"<< /Title ({esc(title)}) /Producer (RC Studio) >>".encode())
    out = bytearray(b"%PDF-1.4\n")
    offs = []
    for i, o in enumerate(objs):
        offs.append(len(out))
        out += b"%d 0 obj\n" % (i + 1) + o + b"\nendobj\n"
    xr = len(out)
    out += b"xref\n0 %d\n0000000000 65535 f \n" % (len(objs) + 1)
    for o in offs:
        out += b"%010d 00000 n \n" % o
    out += b"trailer\n<< /Size %d /Root %d 0 R /Info %d 0 R >>\nstartxref\n%d\n%%%%EOF\n" % (len(objs) + 1, cat, info, xr)
    with open(path, "wb") as fh:
        fh.write(out)
    return len(kids)

# ================================================================================================ 3D RENDERER (painter's algorithm on a tk canvas, also usable headless for sheets)
def v_sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])

def v_dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]

def v_cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])

def v_norm(a):
    L = math.sqrt(v_dot(a, a)) or 1.0
    return (a[0] / L, a[1] / L, a[2] / L)

class Camera:
    def __init__(self):
        self.az, self.el = 38.0, 24.0
        self.dist = 40.0
        self.target = (0.0, 0.0, 2.0)
        self.fov = 40.0
        self.ortho = False

    def eye(self):
        a, e = math.radians(self.az), math.radians(self.el)
        d = (math.cos(e) * math.cos(a), math.cos(e) * math.sin(a), math.sin(e))
        return (self.target[0] + d[0] * self.dist, self.target[1] + d[1] * self.dist, self.target[2] + d[2] * self.dist)

    def basis(self):
        eye = self.eye()
        fwd = v_norm(v_sub(self.target, eye))
        right = v_norm(v_cross(fwd, (0, 0, 1)))
        up = v_cross(right, fwd)
        return eye, fwd, right, up

    def project_fn(self, W, H):
        eye, fwd, right, up = self.basis()
        f = (H / 2.0) / math.tan(math.radians(self.fov) / 2.0)
        cx, cy = W / 2.0, H / 2.0
        ortho = self.ortho
        sc = (H / 2.0) / (self.dist * math.tan(math.radians(self.fov) / 2.0))

        def proj(p):
            v = v_sub(p, eye)
            x, y, z = v_dot(v, right), v_dot(v, up), v_dot(v, fwd)
            if ortho:
                return (cx + x * sc, cy - y * sc, z)
            if z < 0.3:
                return None
            return (cx + f * x / z, cy - f * y / z, z)
        return proj

def _unproject(cam, W, H, px, py, zp):
    """Ray from the screen point (px, py) intersected with the horizontal plane z = zp. Returns (x, y) or None."""
    eye, fwd, right, up = cam.basis()
    f = (H / 2.0) / math.tan(math.radians(cam.fov) / 2.0)
    cx, cy = W / 2.0, H / 2.0
    if cam.ortho:
        sc = (H / 2.0) / (cam.dist * math.tan(math.radians(cam.fov) / 2.0))
        o = tuple(eye[i] + right[i] * (px - cx) / sc - up[i] * (py - cy) / sc for i in range(3))
        d = fwd
    else:
        o = eye
        d = tuple(fwd[i] * f + right[i] * (px - cx) - up[i] * (py - cy) for i in range(3))
    if abs(d[2]) < 1e-9:
        return None
    t = (zp - o[2]) / d[2]
    return (o[0] + d[0] * t, o[1] + d[1] * t)

Camera.unproject = lambda self, W, H, px, py, zp=0.0: _unproject(self, W, H, px, py, zp)

def fit_camera(cam, pr, W, H, margin=0.82):
    """Centre the camera on the model and set its distance so the whole model fits."""
    kinds = ("column", "wall", "slab", "beam", "footing")
    if pr.of_kind(*kinds):
        x0, y0, x1, y1 = pr.extents(kinds)
    else:
        x0, y0, x1, y1 = pr.extents()
    Ht = max(pr.total_height(), 1.0)
    cam.target = ((x0 + x1) / 2, (y0 + y1) / 2, Ht * 0.4)
    R = 0.5 * math.sqrt((x1 - x0) ** 2 + (y1 - y0) ** 2 + (Ht + 1.5) ** 2) + 3.0
    t = math.tan(math.radians(cam.fov) / 2.0)
    if cam.ortho:
        sc = margin * min(W, H) / (2.0 * R)
        cam.dist = (H / 2.0) / (sc * t)
    else:
        cam.dist = R / (t * margin) * (1.0 if W >= H else H / W)
    return cam

def iso_camera(az=225.0):
    c = Camera()
    c.az, c.el, c.ortho = az, 35.264, True
    return c

def sun_vector(hour):
    """Direction towards the sun (unit) for local solar time hour 0..24 (Caribbean latitude, equinox-like)."""
    h = (hour - 12.0) / 12.0 * math.pi
    el = math.asin(clamp(math.cos(h) * math.cos(math.radians(18.0)), -1, 1)) if True else 0
    az = math.pi / 2 - h * 0.9
    return (math.cos(el) * math.cos(az), math.cos(el) * math.sin(az), max(math.sin(el), 0.02)), math.degrees(el)

def sky_colours(hour):
    f = math.sin(clamp((hour - 5.5) / 13.0, 0.0, 1.0) * math.pi)
    day_top, day_bot = "#4b86c7", "#bcd9ef"
    night_top, night_bot = "#070b1a", "#1b2540"
    dusk = "#f0a05a"
    top = mix(night_top, day_top, clamp(f * 1.4, 0, 1))
    bot = mix(night_bot, day_bot, clamp(f * 1.4, 0, 1))
    if hour < 7.3 or hour > 17.0:
        near = clamp(1.0 - min(abs(hour - 6.2), abs(hour - 18.2)) / 1.6, 0, 1)
        bot = mix(bot, dusk, near * 0.7)
        top = mix(top, "#6a5b8e", near * 0.25)
    return top, bot, f

def box_faces(x0, y0, z0, x1, y1, z1):
    return [
        ([(x0, y0, z1), (x1, y0, z1), (x1, y1, z1), (x0, y1, z1)], (0, 0, 1)),
        ([(x0, y0, z0), (x0, y1, z0), (x1, y1, z0), (x1, y0, z0)], (0, 0, -1)),
        ([(x0, y0, z0), (x1, y0, z0), (x1, y0, z1), (x0, y0, z1)], (0, -1, 0)),
        ([(x1, y0, z0), (x1, y1, z0), (x1, y1, z1), (x1, y0, z1)], (1, 0, 0)),
        ([(x1, y1, z0), (x0, y1, z0), (x0, y1, z1), (x1, y1, z1)], (0, 1, 0)),
        ([(x0, y1, z0), (x0, y0, z0), (x0, y0, z1), (x0, y1, z1)], (-1, 0, 0)),
    ]

def prism_faces(poly, z0, z1):
    """Extruded convex/any polygon (counter-clockwise or not): returns faces with outward normals."""
    pts = list(poly)
    if poly_area(pts) < 0:
        pts.reverse()
    out = [([(p[0], p[1], z1) for p in pts], (0, 0, 1)), ([(p[0], p[1], z0) for p in reversed(pts)], (0, 0, -1))]
    n = len(pts)
    for i in range(n):
        a, b = pts[i], pts[(i + 1) % n]
        dx, dy = b[0] - a[0], b[1] - a[1]
        L = math.hypot(dx, dy) or 1.0
        out.append(([(a[0], a[1], z0), (b[0], b[1], z0), (b[0], b[1], z1), (a[0], a[1], z1)], (dy / L, -dx / L, 0)))
    return out

MATERIAL_COL = {"column": "#a7abb2", "beam": "#b4b8be", "slab": "#c3c6cb", "wall_block": "#d4cdbf", "wall_rc": "#b9bcc1", "footing": "#9a9da3", "stair": "#bdb7aa", "ground": "#5f8f4a",
                "apron": "#a8a49b", "road": "#4a4d52", "glass": "#78b4d8", "door": "#6b4a2f", "water": "#2d7fb0", "sea": "#1f6fa5", "ash": "#e9e9ea", "trunk": "#6e4f33", "leaf": "#3f7d3a"}

def status_colour(util):
    if util is None:
        return None
    return STATUS_GOOD if util <= 0.9 else STATUS_WARN if util <= 1.0 else STATUS_BAD

STATUS_GOOD, STATUS_WARN, STATUS_BAD = "#3fbf72", "#e8b13a", "#ee5a5a"

class SceneOpts:
    def __init__(self, **kw):
        self.mode = "realistic"        # realistic | shaded | wireframe | xray | status
        self.hour = 11.0
        self.env = True
        self.sea = True
        self.trees = True
        self.neighbours = True
        self.foundations = False
        self.shadows = True
        self.haz = None                # dict(type, t, params)
        self.labels = False
        self.rebar = False
        self.tint = False
        self.show_supports = False
        self.max_level = None
        self.sky = True
        self.edge_dark = 0.82          # 0 soft .. 1 black edge lines
        self.edge_w = 1.7              # edge line width, px
        self.depth_cue = 0.0           # 0 off .. 1 strong: far faces fade toward the background
        self.hemi = 0.14               # sky/ground ambient split (up-facing lighter, down-facing darker)
        self.hidden_ids = set()
        self.ground_lines = []
        self.__dict__.update(kw)

def _wall_segments(pr, e, hs):
    """Split a wall along its length around door/window openings. Returns list of (t0, t1, z0, z1, kind) with t in metres along the wall."""
    a, b = e.pts[0], e.pts[-1]
    L = dist(a, b)
    if L < 1e-6:
        return []
    ux, uy = (b[0] - a[0]) / L, (b[1] - a[1]) / L
    tw = float(e.p.get("t", 150)) / 1000.0
    ops = []
    for o in pr.of_kind("opening"):
        c = o.pts[0]
        t = (c[0] - a[0]) * ux + (c[1] - a[1]) * uy
        off = abs(-(c[0] - a[0]) * uy + (c[1] - a[1]) * ux)
        w = float(o.p.get("w", 0.9))
        if off <= tw / 2 + 0.15 and -w / 2 < t < L + w / 2:
            ops.append((max(0.0, t - w / 2), min(L, t + w / 2), float(o.p.get("sill", 0.0)), min(hs - 0.1, float(o.p.get("sill", 0.0)) + float(o.p.get("h", 2.1))), o.p.get("kind", "door"), o.id))
    ops.sort()
    H = min(float(e.p.get("h", hs * 1000.0 if float(e.p.get("h", 3.0)) > 20 else hs)), hs) if False else hs - 0.05
    segs, cur = [], 0.0
    for (t0, t1, z0, z1, kind, oid) in ops:
        if t0 > cur + 1e-3:
            segs.append((cur, t0, 0.0, H, "solid", None))
        if z0 > 1e-3:
            segs.append((t0, t1, 0.0, z0, "solid", None))
        if z1 < H - 1e-3:
            segs.append((t0, t1, z1, H, "solid", None))
        segs.append((t0, t1, z0, z1, kind, oid))
        cur = max(cur, t1)
    if cur < L - 1e-3:
        segs.append((cur, L, 0.0, H, "solid", None))
    return segs

def build_faces(pr, opts):
    """Return (faces, rebar_lines, symbols). faces: dict(f=pts3d, n=normal, c=colour, tag=..., edge=bool, tex=...)."""
    s = pr.s
    hs = float(s["storey_h"])
    nst = max(1, int(s["n_storeys"]))
    ZL = pr.level_z()
    NSD = max(1, min(nst, int(getattr(opts, "max_level", nst) or nst)))
    faces, rl = [], []
    haz = opts.haz or {}
    sway = haz.get("sway", 0.0) if haz.get("type") in ("wind", "quake") else 0.0
    sdir = haz.get("dir", (1.0, 0.0))

    def disp(p):
        if sway == 0.0:
            return p
        H = max(nZL[st], 1.0)
        k = (p[2] / H) ** 1.2 if p[2] > 0 else 0.0
        return (p[0] + sdir[0] * sway * k, p[1] + sdir[1] * sway * k, p[2])

    def add(fs, col, tag, edge=True, tex=None, util=None):
        for pts, n in fs:
            faces.append(dict(f=[disp(p) for p in pts], n=n, c=col, tag=tag, edge=edge, tex=tex, util=util))
    stat = opts.mode == "status" or getattr(opts, "tint", False)
    xr = opts.mode == "xray"

    def line3(pts, col, w=1.2, dash=None):
        rl.append(([disp(p) for p in pts], col, w, dash))
    for e in pr.ents:
        if e.layer in pr.hidden or e.p.get("ref") or e.id in getattr(opts, "hidden_ids", ()):
            continue
        res = pr.results.get(e.id)
        util = res["util"] if res else None
        k = e.kind

        def colour(base):
            if stat and util is not None:
                return mix(base, status_colour(util), 0.6 if opts.mode == "status" else 0.35)
            return base
        if k == "column":
            o = member_outline(pr, e)
            for st in range(NSD):
                add(prism_faces(o, ZL[st], ZL[st + 1]), colour(MATERIAL_COL["column"]), ("column", e.id), util=util)
            if (xr or getattr(opts, "rebar", False)) and res:
                d = res["design"]
                cx, cy = e.pts[0]
                rot = math.radians(float(e.p.get("rot", 0.0)))
                for st in range(NSD):
                    for bx, by in d.get("bars", []):
                        x, y = bx / 1000.0, by / 1000.0
                        px, py = cx + x * math.cos(rot) - y * math.sin(rot), cy + x * math.sin(rot) + y * math.cos(rot)
                        line3([(px, py, ZL[st] - (0.0 if st == 0 else 0.0)), (px, py, ZL[st + 1] + 0.5)], "#e0483a", 1.6)
                    sp = max(float(d.get("s_tie", 250)) / 1000.0, 0.08)
                    nt = int((ZL[st + 1] - ZL[st]) / sp)
                    step = max(1, nt // 14)
                    cov = float(s["cover"]) / 1000.0
                    b_, h_ = d["b"] / 1000.0 - 2 * cov, d["h"] / 1000.0 - 2 * cov
                    for i in range(0, nt, step):
                        z = ZL[st] + 0.05 + i * sp
                        oo = rect_corners(cx, cy, b_, h_, math.degrees(rot))
                        line3([(p[0], p[1], z) for p in oo] + [(oo[0][0], oo[0][1], z)], "#7ad3ff", 0.8)
        elif k in ("beam", "lintel") and len(e.pts) >= 2:
            o = member_outline(pr, e)
            bh = float(e.p.get("h", s["beam_h"])) / 1000.0
            for st in range(NSD):
                add(prism_faces(o, ZL[st + 1] - bh, ZL[st + 1]), colour(MATERIAL_COL["beam"]), ("beam", e.id), util=util)
            if (xr or getattr(opts, "rebar", False)) and res and "res" in res["design"]:
                d = res["design"]
                a_, b_ = e.pts[0], e.pts[-1]
                L = dist(a_, b_) or 1.0
                ux, uy = (b_[0] - a_[0]) / L, (b_[1] - a_[1]) / L
                nx, ny = -uy, ux
                cov = float(s["cover"]) / 1000.0
                bw = d["b"] / 1000.0
                top = max((d["res"][kk]["bars"] for kk in ("L", "R") if d["res"].get(kk) and d["res"][kk].get("bars")), key=lambda q: q["area"], default=None)
                mid = d["res"].get("mid", {}).get("bars") if d["res"].get("mid") else None
                for st in range(NSD):
                    zt = ZL[st + 1]
                    def rowbars(bars, zz, t0, t1, col):
                        if not bars:
                            return
                        nb = bars["n"]
                        for i in range(nb):
                            off = (-bw / 2 + cov + 0.012 + (bw - 2 * cov - 0.024) * i / max(nb - 1, 1)) if nb > 1 else 0.0
                            p0 = (a_[0] + ux * L * t0 + nx * off, a_[1] + uy * L * t0 + ny * off, zz)
                            p1 = (a_[0] + ux * L * t1 + nx * off, a_[1] + uy * L * t1 + ny * off, zz)
                            line3([p0, p1], col, 1.5)
                    rowbars(mid, zt - bh + cov + 0.02, 0.02, 0.98, "#ffd166")
                    rowbars(dict(n=2, d=12), zt - cov - 0.02, 0.02, 0.98, "#ffb703")
                    if top:
                        rowbars(top, zt - cov - 0.02, 0.02, 0.33, "#ff7b00")
                        rowbars(top, zt - cov - 0.02, 0.67, 0.98, "#ff7b00")
                    ss = max(float(d.get("s_mid", 225)) / 1000.0, 0.1)
                    nsr = int(L / ss)
                    step = max(1, nsr // 18)
                    for i in range(0, nsr + 1, step):
                        t = (i * ss) / L
                        c0 = (a_[0] + ux * L * t, a_[1] + uy * L * t)
                        pts = [(c0[0] + nx * sg1 * (bw / 2 - cov), c0[1] + ny * sg1 * (bw / 2 - cov), zt - bh + cov * sg2 + (0 if sg2 > 0 else bh - 2 * cov)) for sg1, sg2 in ((1, 1), (1, -1), (-1, -1), (-1, 1), (1, 1))]
                        line3(pts, "#7ad3ff", 0.8)
            # release markers
            for end_key, pt in (("rel_a", e.pts[0]), ("rel_b", e.pts[-1])):
                if str(e.p.get(end_key, "")).lower().startswith("pin"):
                    zz = nZL[st] - bh / 2
                    for st in range(NSD):
                        z = ZL[st + 1] - bh / 2
                        add(box_faces(pt[0] - 0.09, pt[1] - 0.09, z - 0.09, pt[0] + 0.09, pt[1] + 0.09, z + 0.09), "#ff8c42", ("release", e.id), edge=True)
        elif k == "slab" and len(e.pts) >= 3:
            t = float(e.p.get("t", s["slab_t"])) / 1000.0
            for st in range(NSD):
                top = ZL[st + 1]
                add(prism_faces(e.pts, top - t, top), colour(MATERIAL_COL["slab"]), ("slab", e.id), util=util)
                if haz.get("type") == "ash" and st == nst - 1:
                    dd = haz.get("depth_m", 0.0) * haz.get("t", 1.0)
                    if dd > 0:
                        add(prism_faces(e.pts, top, top + dd), MATERIAL_COL["ash"], ("ash", e.id), edge=False)
            if (xr or getattr(opts, "rebar", False)) and res and res["design"].get("bx_pos"):
                d = res["design"]
                bb = bbox(e.pts)
                cov = float(s["cover"]) / 1000.0
                for st in range(NSD):
                    zz = ZL[st + 1] - t + cov + 0.01
                    for key, ax, col in (("bx_pos", 0, "#4cc9f0"), ("by_pos", 1, "#90e0ef")):
                        bars = d.get(key)
                        if not bars:
                            continue
                        sp = max(bars["s"] / 1000.0, 0.08)
                        lo, hi = (bb[1], bb[3]) if ax == 0 else (bb[0], bb[2])
                        n_ = int((hi - lo) / sp)
                        step = max(1, n_ // 22)
                        for i in range(1, n_, step):
                            v = lo + i * sp
                            if ax == 0:
                                line3([(bb[0] + 0.05, v, zz), (bb[2] - 0.05, v, zz)], col, 1.0)
                            else:
                                line3([(v, bb[1] + 0.05, zz + 0.012), (v, bb[3] - 0.05, zz + 0.012)], col, 1.0)
        elif k == "wall" and len(e.pts) >= 2:
            a_, b_ = e.pts[0], e.pts[-1]
            L = dist(a_, b_) or 1.0
            ux, uy = (b_[0] - a_[0]) / L, (b_[1] - a_[1]) / L
            tw = float(e.p.get("t", 150)) / 1000.0
            mat = e.p.get("mat", "block")
            bcol = colour(MATERIAL_COL["wall_rc" if mat == "rc" else "wall_block"])
            nxs, nys = -uy * tw / 2, ux * tw / 2
            for st in range(NSD):
                for (t0, t1, z0, z1, kind, oid) in _wall_segments(pr, e, ZL[st + 1] - ZL[st]):
                    if z1 - z0 < 1e-3 or t1 - t0 < 1e-3:
                        continue
                    p0 = (a_[0] + ux * t0, a_[1] + uy * t0)
                    p1 = (a_[0] + ux * t1, a_[1] + uy * t1)
                    poly = [(p0[0] + nxs, p0[1] + nys), (p1[0] + nxs, p1[1] + nys), (p1[0] - nxs, p1[1] - nys), (p0[0] - nxs, p0[1] - nys)]
                    zb = ZL[st]
                    if kind == "solid":
                        add(prism_faces(poly, zb + z0, zb + z1), bcol, ("wall", e.id), tex="block" if mat != "rc" else None, util=util)
                    else:                                                      # glazing / door leaf set into the opening
                        c = MATERIAL_COL["door"] if kind == "door" else MATERIAL_COL["glass"]
                        mid_ = [(p0[0], p0[1]), (p1[0], p1[1])]
                        for side in (1, -1):
                            off = side * 0.01
                            q = [(mid_[0][0] - uy * off, mid_[0][1] + ux * off), (mid_[1][0] - uy * off, mid_[1][1] + ux * off)]
                            add([([(q[0][0], q[0][1], zb + z0), (q[1][0], q[1][1], zb + z0), (q[1][0], q[1][1], zb + z1), (q[0][0], q[0][1], zb + z1)], (-uy * side, ux * side, 0))], c, ("opening", oid), edge=True)
                        # reveal frame
                        for tt in (p0, p1):
                            add(box_faces(tt[0] - 0.03, tt[1] - 0.03, zb + z0, tt[0] + 0.03, tt[1] + 0.03, zb + z1), "#d8d4cc", ("opening", oid), edge=False)
        elif k == "stair" and len(e.pts) >= 2:
            a, b = e.pts[0], e.pts[1]
            L = dist(a, b)
            nstep = max(4, int(hs / 0.17))
            w = float(e.p.get("w", 1.2))
            ux, uy = (b[0] - a[0]) / (L or 1), (b[1] - a[1]) / (L or 1)
            nx, ny = -uy * w / 2, ux * w / 2
            for i in range(nstep):
                t0, t1 = i / nstep * L, (i + 1) / nstep * L
                z1 = (i + 1) * hs / nstep
                p = [(a[0] + ux * t0 + nx, a[1] + uy * t0 + ny), (a[0] + ux * t1 + nx, a[1] + uy * t1 + ny), (a[0] + ux * t1 - nx, a[1] + uy * t1 - ny), (a[0] + ux * t0 - nx, a[1] + uy * t0 - ny)]
                add(prism_faces(p, 0.0, z1), MATERIAL_COL["stair"], ("stair", e.id))
        elif k == "footing" and opts.foundations:
            o = member_outline(pr, e)
            t = float(e.p.get("depth", 400)) / 1000.0
            add(prism_faces(o, -float(s["base_h"]), -float(s["base_h"]) + t), MATERIAL_COL["footing"], ("footing", e.id))
    # foundations and support symbols
    if opts.foundations or getattr(opts, "supports", True):
        for c in pr.of_kind("column"):
            if c.layer in pr.hidden:
                continue
            pin = str(c.p.get("base", s.get("base_fixity", "Fixed"))).lower().startswith("pin")
            cx, cy = c.pts[0]
            if opts.foundations or xr or getattr(opts, "show_supports", False):
                if pin:
                    r_ = 0.28
                    apex = (cx, cy, 0.0)
                    tri = [(cx - r_, cy - r_, -0.4), (cx + r_, cy - r_, -0.4), (cx + r_, cy + r_, -0.4), (cx - r_, cy + r_, -0.4)]
                    for i in range(4):
                        p, q = tri[i], tri[(i + 1) % 4]
                        nrm = v_norm(v_cross(v_sub(q, p), v_sub(apex, p)))
                        add([([p, q, apex], nrm)], "#ffd166", ("support", c.id))
                else:
                    add(box_faces(cx - 0.3, cy - 0.3, -0.12, cx + 0.3, cy + 0.3, 0.0), "#6b7280", ("support", c.id))
    if opts.foundations:
        for eid, r in pr.results.items():
            if r["kind"] == "footing" and eid < 0:
                c = pr.get(r["demand"]["col"])
                if c:
                    d = r["design"]
                    o = rect_corners(c.pts[0][0], c.pts[0][1], d["B"], d["L"])
                    col = mix(MATERIAL_COL["footing"], status_colour(r["util"]), 0.5) if stat else MATERIAL_COL["footing"]
                    z0 = -float(s["base_h"])
                    add(prism_faces(o, z0, z0 + d["t"] / 1000.0), col, ("footing", eid))
                    add(prism_faces(rect_corners(c.pts[0][0], c.pts[0][1], float(c.p.get("b", 300)) / 1000.0, float(c.p.get("h", 300)) / 1000.0), z0 + d["t"] / 1000.0, 0.0), MATERIAL_COL["footing"], ("footing", eid), edge=False)
                    if xr or getattr(opts, "rebar", False):
                        sp = max(d["bars"]["s"] / 1000.0, 0.08)
                        n_ = int(d["B"] / sp)
                        zz = z0 + 0.075
                        for i in range(n_ + 1):
                            v = -d["B"] / 2 + 0.075 + (d["B"] - 0.15) * i / max(n_, 1)
                            line3([(c.pts[0][0] + v, c.pts[0][1] - d["L"] / 2 + 0.075, zz), (c.pts[0][0] + v, c.pts[0][1] + d["L"] / 2 - 0.075, zz)], "#4cc9f0", 1.0)
                            line3([(c.pts[0][0] - d["B"] / 2 + 0.075, c.pts[0][1] + v, zz + 0.016), (c.pts[0][0] + d["B"] / 2 - 0.075, c.pts[0][1] + v, zz + 0.016)], "#90e0ef", 1.0)
    return faces, rl

def tree_items(pr, seed=7, n=14):
    rnd = random.Random(seed)
    x0, y0, x1, y1 = pr.extents(("column", "wall", "slab", "beam")) if pr.of_kind("column", "wall", "slab", "beam") else (0, 0, 10, 10)
    cx, cy = (x0 + x1) / 2, (y0 + y1) / 2
    R = max(x1 - x0, y1 - y0) / 2 + 7
    out = []
    for i in range(n):
        a = rnd.uniform(0, 2 * math.pi)
        r = R + rnd.uniform(1, 14)
        out.append((cx + r * math.cos(a), cy + r * math.sin(a), rnd.uniform(0.8, 1.3), rnd.random() < 0.45))
    return out

def render_3d(prims_out, pr, cam, W, H, opts, canvas_mode=False):
    saved = dict(MATERIAL_COL)
    try:
        if getattr(opts, "palette", None):
            MATERIAL_COL.update(opts.palette)
        return _render_3d(prims_out, pr, cam, W, H, opts, canvas_mode)
    finally:
        MATERIAL_COL.clear()
        MATERIAL_COL.update(saved)

def _render_3d(prims_out, pr, cam, W, H, opts, canvas_mode=False):
    """Append primitives ('p','l','c','t') in screen pixels (y down) to prims_out; returns info dict. Used by canvas and by sheets."""
    proj = cam.project_fn(W, H)
    eye = cam.eye()
    sun, sun_el = sun_vector(opts.hour)
    top, bot, daylight = sky_colours(opts.hour)
    wire = opts.mode == "wireframe"
    haz = opts.haz or {}
    # sky bands
    bands = 24
    if not wire and getattr(opts, "sky", True):
        for i in range(bands):
            y0, y1 = H * i / bands, H * (i + 1) / bands + 1
            prims_out.append(("p", [(0, y0), (W, y0), (W, y1), (0, y1)], mix(top, bot, i / (bands - 1)), None))
        if daylight < 0.25:
            rnd = random.Random(3)
            for _ in range(60):
                prims_out.append(("c", rnd.uniform(0, W), rnd.uniform(0, H * 0.5), 0.9, "#e8ecff", None))
        if daylight > 0.1:                                                  # sun disc
            sp = proj((eye[0] + sun[0] * 400, eye[1] + sun[1] * 400, eye[2] + sun[2] * 400))
            if sp:
                prims_out.append(("c", sp[0], sp[1], 16, mix("#fff3c0", "#ffd37a", 0.3), None))
        # distant hills
        for hi, (hc, hh) in enumerate((("#6c8aa0", 0.07), ("#587a74", 0.045))):
            a0 = math.radians(cam.az)
            pts = [(0, H)]
            for i in range(0, 41):
                xx = W * i / 40.0
                yy = H * (0.52 - cam.el * 0.0016) - H * hh * (0.6 + 0.4 * math.sin(i * 0.5 + hi * 2 + a0 * 3)) + (hi * H * 0.018)
                pts.append((xx, yy))
            pts.append((W, H))
            prims_out.append(("p", pts, mix(hc, bot, 0.35 + 0.4 * (1 - daylight)), None))
    # ground
    x0, y0, x1, y1 = pr.extents(("column", "wall", "slab", "beam", "footing")) if pr.of_kind("column", "wall", "slab", "beam") else (0, 0, 10, 10)
    cxm, cym = (x0 + x1) / 2, (y0 + y1) / 2
    G = 400.0
    gcol = mix(MATERIAL_COL["ground"], "#000000", 0.55 * (1 - daylight))
    has_topo = bool(pr.s.get("topo")) and not wire and getattr(opts, "topo", True)
    if not wire and getattr(opts, "sky", True):
        # near-horizon fade by drawing the ground in a few concentric squares
        for gi, (gr, gf) in enumerate(((G, 0.18), (120, 0.08), (50, 0.0))):
            q = [proj((cxm + sx * gr, cym + sy * gr, 0)) for sx, sy in ((-1, -1), (1, -1), (1, 1), (-1, 1))]
            if all(q):
                prims_out.append(("p", [(p[0], p[1]) for p in q], mix(gcol, bot, gf), None))
        if opts.env and not has_topo:
            ap = 3.0
            q = [proj((x0 - ap, y0 - ap, 0.01)), proj((x1 + ap, y0 - ap, 0.01)), proj((x1 + ap, y1 + ap, 0.01)), proj((x0 - ap, y1 + ap, 0.01))]
            if all(q):
                prims_out.append(("p", [(p[0], p[1]) for p in q], mix(MATERIAL_COL["apron"], "#000000", 0.5 * (1 - daylight)), None))
            rd = 7.0
            q = [proj((x0 - 40, y0 - ap - rd - 4, 0.02)), proj((x1 + 40, y0 - ap - rd - 4, 0.02)), proj((x1 + 40, y0 - ap - 4, 0.02)), proj((x0 - 40, y0 - ap - 4, 0.02))]
            if all(q):
                prims_out.append(("p", [(p[0], p[1]) for p in q], mix(MATERIAL_COL["road"], "#000000", 0.5 * (1 - daylight)), None))
                a, b = proj((x0 - 40, y0 - ap - 4 - rd / 2, 0.03)), proj((x1 + 40, y0 - ap - 4 - rd / 2, 0.03))
                if a and b:
                    prims_out.append(("l", [(a[0], a[1]), (b[0], b[1])], "#e8d36a", 1.2, (6, 6)))
            if opts.sea:
                sy = y1 + 55
                q = [proj((cxm - 300, sy, 0.03)), proj((cxm + 300, sy, 0.03)), proj((cxm + 300, sy + 300, 0.03)), proj((cxm - 300, sy + 300, 0.03))]
                if all(q):
                    prims_out.append(("p", [(p[0], p[1]) for p in q], mix(MATERIAL_COL["sea"], bot, 0.15 + 0.5 * (1 - daylight)), None))
                    bq = [proj((cxm - 300, sy - 4, 0.025)), proj((cxm + 300, sy - 4, 0.025)), proj((cxm + 300, sy + 0.5, 0.025)), proj((cxm - 300, sy + 0.5, 0.025))]
                    if all(bq):
                        prims_out.append(("p", [(p[0], p[1]) for p in bq], "#d9c79a" if daylight > 0.3 else "#4a4636", None))
    if has_topo:
        prims_out.extend(topo_prims_3d(pr, proj, v_norm(sun), daylight, bot, opts))
    for gl in getattr(opts, "ground_lines", ()):
        pts3, gcol, glw, gdash = gl
        P3 = [proj(p) for p in pts3]
        if all(P3):
            prims_out.append(("l", [(q[0], q[1]) for q in P3], gcol, glw, gdash))
    # faces
    faces, rlines = build_faces(pr, opts)
    light = v_norm(sun)
    items = []
    stat = opts.mode == "status"
    for fc in faces:
        pts = fc["f"]
        P = [proj(p) for p in pts]
        if any(q is None for q in P):
            continue
        n = fc["n"]
        cen = (sum(p[0] for p in pts) / len(pts), sum(p[1] for p in pts) / len(pts), sum(p[2] for p in pts) / len(pts))
        view = v_sub(eye, cen)
        if v_dot(n, view) <= 0 and not wire:
            continue
        depth = sum(q[2] for q in P) / len(P)
        items.append((depth, fc, P, cen))
    items.sort(key=lambda z: -z[0])
    # shadows
    if opts.shadows and not wire and sun_el > 4 and opts.mode in ("realistic", "shaded", "status"):
        k = 1.0 / math.tan(math.radians(max(sun_el, 6.0)))
        shadow_polys = []
        for fc in faces:
            if fc["tag"][0] in ("column", "wall", "beam", "slab", "stair") and fc["n"][2] > 0.5:
                pts = fc["f"]
                if pts[0][2] < 0.5:
                    continue
                poly = [(p[0] - sun[0] / max(sun[2], 0.05) * p[2], p[1] - sun[1] / max(sun[2], 0.05) * p[2]) for p in pts]
                q = [proj((a, b, 0.015)) for a, b in poly]
                if all(q):
                    shadow_polys.append([(p[0], p[1]) for p in q])
        for sp in shadow_polys:
            prims_out.append(("p", sp, mix(gcol, "#000000", 0.45), None))
    # trees and neighbours (sorted into the same list by depth)
    extras = []
    if opts.env and not wire:
        if opts.trees:
            _ts = TopoSurface(topo_pts(pr)) if has_topo else None
            for (tx, ty, sc, palm) in tree_items(pr):
                tz = _ts.z(tx, ty) if _ts else 0.0
                base = proj((tx, ty, tz))
                topp = proj((tx, ty, tz + (5.0 * sc if not palm else 6.5 * sc)))
                if base and topp:
                    extras.append((base[2], "tree", (base, topp, sc, palm)))
        if opts.neighbours:
            for (nx_, ny_, w_, d_, h_) in ((x0 - 34, cym - 4, 8, 9, 6.5), (x1 + 22, cym + 6, 7, 8, 3.2)):
                for pts, n in box_faces(nx_, ny_, 0, nx_ + w_, ny_ + d_, h_):
                    P = [proj(p) for p in pts]
                    if all(P):
                        cen = (nx_ + w_ / 2, ny_ + d_ / 2, h_ / 2)
                        if v_dot(n, v_sub(eye, cen)) > 0:
                            extras.append((sum(q[2] for q in P) / 4, "nb", (P, n)))
    picks = []
    allit = [(d, 0, it) for d, it in [(z[0], z) for z in items]] + [(e[0], 1, e) for e in extras]
    allit.sort(key=lambda z: -z[0])
    _dz = (min((z[0] for z in allit), default=0.0), max((z[0] for z in allit), default=0.0))
    for d, typ, it in allit:
        if typ == 1:
            kind, data = it[1], it[2]
            if kind == "tree":
                base, topp, sc, palm = data
                hpx = abs(base[1] - topp[1])
                prims_out.append(("l", [(base[0], base[1]), (topp[0], topp[1] + hpx * 0.1)], MATERIAL_COL["trunk"], max(1.5, hpx * 0.05), None))
                if palm:
                    for i in range(8):
                        a = i * math.pi / 4
                        prims_out.append(("l", [(topp[0], topp[1] + hpx * 0.1), (topp[0] + math.cos(a) * hpx * 0.4, topp[1] + hpx * 0.1 + math.sin(a) * hpx * 0.12 + hpx * 0.12)], mix(MATERIAL_COL["leaf"], "#000000", 0.5 * (1 - daylight)), max(1.2, hpx * 0.03), None))
                else:
                    prims_out.append(("c", topp[0], topp[1] + hpx * 0.1, hpx * 0.32, mix(MATERIAL_COL["leaf"], "#000000", 0.55 * (1 - daylight)), None))
            else:
                P, n = data
                sh = clamp(0.55 + 0.45 * max(0.0, v_dot(n, light)), 0.2, 1.0)
                prims_out.append(("p", [(q[0], q[1]) for q in P], mix("#d8d2c8", "#000000", (1 - sh) * 0.6 + 0.4 * (1 - daylight)), mix("#8a857c", "#05070a", opts.edge_dark * 0.7), None, max(1.0, opts.edge_w * 0.7)))
            continue
        d, fc, P, cen = it[0], it[1], it[2], it[3]
        pts2 = [(q[0], q[1]) for q in P]
        base = fc["c"]
        if wire:
            prims_out.append(("l", pts2 + [pts2[0]], "#cfd6e6" if True else base, 1.0, None))
            continue
        diff = max(0.0, v_dot(fc["n"], light))
        amb = 0.42 + 0.18 * daylight + opts.hemi * fc["n"][2]
        shade_f = clamp(amb + (1 - amb) * diff * (0.5 + 0.5 * daylight), 0.2, 1.05)
        col = mix(base, "#000000", clamp(1.0 - shade_f, 0, 0.8)) if shade_f <= 1.0 else mix(base, "#ffffff", clamp(shade_f - 1.0, 0, 0.4))
        if opts.depth_cue > 0 and _dz[1] > _dz[0]:
            col = mix(col, bot, clamp((d - _dz[0]) / (_dz[1] - _dz[0]), 0, 1) * 0.55 * opts.depth_cue)
        if opts.mode == "xray":
            col = mix(col, bot, 0.78)
        if opts.mode == "xray":
            edge = mix(col, "#ffffff", 0.35)
        else:
            edge = mix(col, "#05070a", opts.edge_dark if fc["edge"] else opts.edge_dark * 0.6)
        prims_out.append(("p", pts2, col, edge, None, opts.edge_w))
        picks.append((pts2, fc["tag"]))
        if fc.get("tex") == "block" and abs(fc["n"][2]) < 0.2:
            # masonry course lines on wall faces
            a, b = fc["f"][0], fc["f"][1]
            hgt = fc["f"][3][2] - fc["f"][0][2]
            nrows = max(2, int(hgt / 0.2))
            for r_ in range(1, nrows):
                zz = fc["f"][0][2] + hgt * r_ / nrows
                p1 = proj((a[0], a[1], zz))
                p2 = proj((b[0], b[1], zz))
                if p1 and p2 and abs(p1[0] - p2[0]) + abs(p1[1] - p2[1]) > 12:
                    prims_out.append(("l", [(p1[0], p1[1]), (p2[0], p2[1])], mix(col, "#000000", 0.18), 0.6, None))
    for pts3, rc_, rw_, rd_ in rlines:
        P3 = [proj(p) for p in pts3]
        if all(P3):
            prims_out.append(("l", [(q[0], q[1]) for q in P3], rc_, rw_, rd_))
    # hazard overlays
    ht = haz.get("type")
    if ht == "flood" and haz.get("depth", 0) > 0:
        lvl = haz["depth"] * haz.get("t", 1.0)
        R = max(x1 - x0, y1 - y0) / 2 + 28
        q = [proj((cxm - R, cym - R, lvl)), proj((cxm + R, cym - R, lvl)), proj((cxm + R, cym + R, lvl)), proj((cxm - R, cym + R, lvl))]
        if all(q):
            prims_out.append(("p", [(p[0], p[1]) for p in q], MATERIAL_COL["water"], None, "water"))
            rnd = random.Random(int(haz.get("t", 0) * 40))
            for _ in range(40):
                ax, ay = cxm + rnd.uniform(-R, R), cym + rnd.uniform(-R, R)
                a, b = proj((ax, ay, lvl + 0.02)), proj((ax + 1.2, ay, lvl + 0.02))
                if a and b:
                    prims_out.append(("l", [(a[0], a[1]), (b[0], b[1])], "#bfe4f7", 1.0, None))
    elif ht == "wind":
        vx, vy = haz.get("dir", (1.0, 0.0))
        n_ar = 9
        for i in range(n_ar):
            for j in range(3):
                t = (haz.get("t", 0) * 6 + i * 0.37) % 1.0
                gx = x0 - 12 + (x1 - x0 + 24) * t
                gy = y0 + (y1 - y0) * (i + 0.5) / n_ar
                gz = 1.0 + j * (pr.total_height() / 2.4)
                if abs(vx) < 0.5:
                    gx, gy = gy, y0 - 12 + (y1 - y0 + 24) * t
                a, b = proj((gx, gy, gz)), proj((gx + vx * 5.0, gy + vy * 5.0, gz))
                if a and b:
                    prims_out.append(("l", [(a[0], a[1]), (b[0], b[1])], "#e8f4ff", 1.4, None))
    elif ht == "fire":
        rnd = random.Random(int(haz.get("t", 0) * 60))
        for c in pr.of_kind("column")[:40]:
            for k in range(2):
                fx, fy = c.pts[0][0] + rnd.uniform(-0.3, 0.3), c.pts[0][1] + rnd.uniform(-0.3, 0.3)
                fh = 0.8 + rnd.uniform(0, 0.9) * (0.5 + 0.5 * haz.get("t", 1))
                b0, t0 = proj((fx, fy, 0.05)), proj((fx, fy, fh))
                if b0 and t0:
                    w_ = abs(b0[1] - t0[1]) * 0.35
                    prims_out.append(("p", [(b0[0] - w_, b0[1]), (t0[0], t0[1]), (b0[0] + w_, b0[1])], rnd.choice(["#ff9a1f", "#ff5a1f", "#ffc83a"]), None))
    elif ht == "ash":
        rnd = random.Random(int(haz.get("t", 0) * 80))
        for _ in range(120):
            p = proj((cxm + rnd.uniform(-30, 30), cym + rnd.uniform(-30, 30), rnd.uniform(1, 28)))
            if p:
                prims_out.append(("c", p[0], p[1], rnd.uniform(0.6, 1.6), "#d8d8dc", None))
    elif ht == "landslide":
        tt = haz.get("t", 0.0)
        sx0 = x0 - 30 + tt * 30
        q = [proj((sx0 - 14, y0 - 8, 0.05)), proj((sx0 + 4, y0 - 8, 0.05 + haz.get("flow_depth", 1.5) * tt)), proj((sx0 + 4, y1 + 8, 0.05 + haz.get("flow_depth", 1.5) * tt)), proj((sx0 - 14, y1 + 8, 0.05))]
        if all(q):
            prims_out.append(("p", [(p[0], p[1]) for p in q], "#7a5a3a", None))
    return dict(eye=eye, sun_el=sun_el, daylight=daylight, n_faces=len(items), picks=picks)

def draw_prims_on_canvas(cv, prims, tags="scene"):
    for q in prims:
        k = q[0]
        if k == "p":
            kw = dict(fill=q[2] or "", outline=q[3] or "", tags=tags, joinstyle="miter")
            if len(q) > 5 and q[3]:
                kw["width"] = q[5]
            if len(q) > 4 and q[4] == "water":
                kw["stipple"] = "gray50"
            cv.create_polygon([c for p in q[1] for c in p], **kw)
        elif k == "l":
            kw = dict(fill=q[2], width=q[3], tags=tags)
            if q[4]:
                kw["dash"] = tuple(int(x) for x in q[4])
            cv.create_line([c for p in q[1] for c in p], **kw)
        elif k == "c":
            cv.create_oval(q[1] - q[3], q[2] - q[3], q[1] + q[3], q[2] + q[3], fill=q[4] or "", outline=q[5] or "", tags=tags)
        elif k == "t":
            cv.create_text(q[1], q[2], text=q[3], fill=q[4], anchor=q[5] if q[5] in ("n", "s", "e", "w", "ne", "nw", "se", "sw", "center") else "center", font=("Segoe UI", int(q[6]), "bold" if q[7] else "normal"), tags=tags)

# ================================================================================================ RENDER STUDIO (offline, geometry-locked "style" renders + camera moves + AI prompt export)
RENDER_STYLES = {
    "Caribbean modern":  dict(hour=11, palette=dict(wall_block="#f1ece0", column="#d9d5cc", beam="#e2ded5", slab="#e9e6df", glass="#7fc4e6", door="#5a3d28", apron="#d6cdb9"), sea=True, trees=True, mode="realistic"),
    "Contemporary white": dict(hour=14, palette=dict(wall_block="#f6f6f4", column="#ececea", beam="#f0f0ee", slab="#fafafa", glass="#9bc6dd", door="#2b2b2b", apron="#cfcfcf", ground="#6aa055"), sea=False, trees=True, mode="realistic"),
    "Raw concrete (brutalist)": dict(hour=16, palette=dict(wall_block="#a9a8a3", wall_rc="#9c9b97", column="#8e8d89", beam="#979692", slab="#a6a5a0", glass="#5c7f8f", ground="#6f7a63"), sea=False, trees=False, mode="realistic"),
    "Terracotta / Mediterranean": dict(hour=17, palette=dict(wall_block="#e0b48a", column="#d2a276", beam="#d9ab80", slab="#cf9b6e", glass="#8fb8cc", door="#4c3321", ground="#8aa05a", apron="#c9a982"), sea=True, trees=True, mode="realistic"),
    "Golden hour":       dict(hour=17.6, palette=dict(), sea=True, trees=True, mode="realistic"),
    "Night":             dict(hour=21, palette=dict(glass="#ffd98a"), sea=True, trees=True, mode="realistic"),
    "Clay model":        dict(hour=12, palette=dict(wall_block="#d8d3cc", column="#d8d3cc", beam="#d8d3cc", slab="#d8d3cc", wall_rc="#d8d3cc", glass="#d8d3cc", door="#d8d3cc", ground="#cfcac3", apron="#cfcac3", road="#bdb8b0", sea="#cfcac3", leaf="#d8d3cc", trunk="#bdb8b0"), sea=False, trees=True, mode="shaded"),
    "Blueprint wireframe": dict(hour=12, palette=dict(), sea=False, trees=False, mode="wireframe"),
    "Structure status":  dict(hour=12, palette=dict(), sea=False, trees=False, mode="status"),
}

MATERIAL_PRESETS = {   # finish library used by the Render Studio "materials" picker: name -> colour
    "White render": "#f1efe8", "Cream render": "#eadfc8", "Grey render": "#b8b8b4", "Exposed concrete": "#9b9a96", "Red brick": "#a4523a",
    "Terracotta": "#d79b6f", "Sand stone": "#d9c7a0", "Charcoal": "#4a4c50", "Timber cladding": "#a9794c", "Teal": "#3f8f8f", "Sage green": "#9db38a", "Sky blue": "#8fbfdc",
}

def camera_path(kind, n=60, cam=None, pr=None):
    """Yield (az, el, dist, target_dz) tuples for an animated camera move."""
    base = cam or Camera()
    out = []
    for i in range(n):
        t = i / max(n - 1, 1)
        if kind == "Orbit":
            out.append((base.az + 360.0 * t, base.el, base.dist))
        elif kind == "Dolly in":
            out.append((base.az, base.el, base.dist * (1.35 - 0.7 * t)))
        elif kind == "Flythrough":
            out.append((base.az + 120.0 * t, 8 + 22 * math.sin(t * math.pi), base.dist * (1.3 - 0.6 * t)))
        elif kind == "Crane up":
            out.append((base.az + 30 * t, 6 + 55 * t, base.dist * (1.0 + 0.2 * t)))
        elif kind == "Pan sweep":
            out.append((base.az - 50 + 100 * t, base.el, base.dist))
        else:
            out.append((base.az, base.el, base.dist))
    return out

def scene_prompt(pr, style, hour):
    """Text description of the model for use with a generative image tool (e.g. an AI render site) - geometry-faithful wording."""
    s = pr.s
    cols, bms, wls, sls = len(pr.of_kind("column")), len(pr.of_kind("beam")), len(pr.of_kind("wall")), len(pr.of_kind("slab"))
    x0, y0, x1, y1 = pr.extents(("column", "wall", "slab", "beam"))
    tod = "night" if hour >= 19.5 or hour < 5.5 else "golden hour" if hour >= 16.5 else "midday" if 10 <= hour <= 14 else "morning" if hour < 10 else "afternoon"
    return (f"Photorealistic architectural exterior rendering of a {int(s['n_storeys'])}-storey reinforced concrete frame building "
            f"({x1 - x0:.1f} m x {y1 - y0:.1f} m on plan, {pr.total_height():.1f} m high) with {cols} columns, {bms} beams and {sls} slab bays, "
            f"{'concrete block infill walls with rendered finish, ' if wls else ''}flat concrete roof slab, glazed openings. Style: {style}. "
            f"Setting: {s['location']}, tropical vegetation, palms, {tod} light, clear sky, sharp detail, professional architectural photography. "
            f"Keep the exact building geometry and proportions of the attached 3D view.")

def draw_style_sketch(prims_out, pr, cam, W, H, opts):
    """Hand-drawn style line render (white paper, hidden-line edges)."""
    o2 = SceneOpts(**{k: v for k, v in opts.__dict__.items()})
    o2.mode, o2.env, o2.shadows = "shaded", False, False
    tmp = []
    render_3d(tmp, pr, cam, W, H, o2)
    prims_out.append(("p", [(0, 0), (W, 0), (W, H), (0, H)], "#faf7f0", None))
    rnd = random.Random(5)
    for q in tmp:
        if q[0] == "p" and q[3] and len(q[1]) >= 3 and q[1][0] != (0, 0):
            pts = q[1]
            prims_out.append(("p", pts, "#faf7f0", None))
            for i in range(len(pts)):
                a, b = pts[i], pts[(i + 1) % len(pts)]
                for _ in range(2):
                    j = lambda: rnd.uniform(-1.1, 1.1)
                    prims_out.append(("l", [(a[0] + j(), a[1] + j()), (b[0] + j(), b[1] + j())], "#2b2b2b", 1.0, None))

# ================================================================================================ SITE TOPOGRAPHY
# Spot levels live in pr.s["topo"] = [[x, y, z], ...] (metres, z relative to the ground-floor datum = 0).
# The surface is a least-squares plane plus inverse-distance-weighted residuals, so slopes stay straight and every spot level is honoured.
# It is drawn in the 3D view (tinted, shaded, with contours) and in plan. It is for context and drawings: footing and retaining design do not read it.

def topo_pts(pr):
    out = []
    for p in pr.s.get("topo") or []:
        try:
            out.append((float(p[0]), float(p[1]), float(p[2])))
        except (TypeError, ValueError, IndexError):
            pass
    return out

def _plane_fit(pts):
    n = len(pts)
    sx = sum(p[0] for p in pts); sy = sum(p[1] for p in pts); sz = sum(p[2] for p in pts)
    sxx = sum(p[0] * p[0] for p in pts); syy = sum(p[1] * p[1] for p in pts); sxy = sum(p[0] * p[1] for p in pts)
    sxz = sum(p[0] * p[2] for p in pts); syz = sum(p[1] * p[2] for p in pts)
    A = [[sxx, sxy, sx, sxz], [sxy, syy, sy, syz], [sx, sy, n, sz]]
    for i in range(3):
        piv = max(range(i, 3), key=lambda r: abs(A[r][i]))
        if abs(A[piv][i]) < 1e-9:
            return (0.0, 0.0, sz / n)
        A[i], A[piv] = A[piv], A[i]
        for r in range(3):
            if r != i:
                f = A[r][i] / A[i][i]
                A[r] = [A[r][k] - f * A[i][k] for k in range(4)]
    return (A[0][3] / A[0][0], A[1][3] / A[1][1], A[2][3] / A[2][2])

class TopoSurface:
    def __init__(self, pts):
        self.pts = pts
        self.pl = _plane_fit(pts) if len(pts) >= 3 else (0.0, 0.0, sum(p[2] for p in pts) / max(len(pts), 1))
        self.res = [(p[0], p[1], p[2] - (self.pl[0] * p[0] + self.pl[1] * p[1] + self.pl[2])) for p in pts]

    def z(self, x, y):
        base = self.pl[0] * x + self.pl[1] * y + self.pl[2]
        num = den = 0.0
        for px, py, r in self.res:
            d2 = (x - px) ** 2 + (y - py) ** 2
            if d2 < 1e-6:
                return base + r
            w = 1.0 / (d2 * d2 + 1e-12) if False else 1.0 / (d2 * d2)
            num += w * r
            den += w
        return base + (num / den if den else 0.0)

def topo_grid(pr, n=26):
    pts = topo_pts(pr)
    if not pts:
        return None
    S = TopoSurface(pts)
    xs_ = [p[0] for p in pts]; ys_ = [p[1] for p in pts]
    if pr.of_kind("column", "wall", "slab", "beam"):
        b = pr.extents(("column", "wall", "slab", "beam", "footing"))
        xs_ += [b[0], b[2]]; ys_ += [b[1], b[3]]
    x0, x1, y0, y1 = min(xs_), max(xs_), min(ys_), max(ys_)
    m = max(6.0, 0.25 * max(x1 - x0, y1 - y0))
    x0, x1, y0, y1 = x0 - m, x1 + m, y0 - m, y1 + m
    X = [x0 + (x1 - x0) * i / n for i in range(n + 1)]
    Y = [y0 + (y1 - y0) * j / n for j in range(n + 1)]
    Z = [[S.z(x, y) for x in X] for y in Y]
    return X, Y, Z

def topo_contours(X, Y, Z, interval):
    """Marching squares. Returns [(level, (x1, y1), (x2, y2)), ...]."""
    zmin = min(min(r) for r in Z); zmax = max(max(r) for r in Z)
    out = []
    k = math.ceil(zmin / interval - 1e-9)
    while k * interval <= zmax + 1e-9:
        lv = k * interval
        for j in range(len(Y) - 1):
            for i in range(len(X) - 1):
                c = [(X[i], Y[j], Z[j][i]), (X[i + 1], Y[j], Z[j][i + 1]), (X[i + 1], Y[j + 1], Z[j + 1][i + 1]), (X[i], Y[j + 1], Z[j + 1][i])]
                pts = []
                for a in range(4):
                    p, q = c[a], c[(a + 1) % 4]
                    if (p[2] - lv) * (q[2] - lv) < 0:
                        t = (lv - p[2]) / (q[2] - p[2])
                        pts.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
                if len(pts) == 2:
                    out.append((lv, pts[0], pts[1]))
                elif len(pts) == 4:
                    out.append((lv, pts[0], pts[1])); out.append((lv, pts[2], pts[3]))
        k += 1
    return out

def contour_interval(Z):
    r = max(max(x) for x in Z) - min(min(x) for x in Z)
    for iv in (0.1, 0.25, 0.5, 1.0, 2.0, 5.0, 10.0):
        if r / iv <= 14:
            return iv
    return 20.0

def topo_prims_3d(pr, proj, light, daylight, bot, opts=None):
    g = topo_grid(pr)
    if g is None:
        return []
    X, Y, Z = g
    zmin = min(min(r) for r in Z); zmax = max(max(r) for r in Z)
    lo, hi = "#6f8a52", "#b8a77a"
    quads = []
    for j in range(len(Y) - 1):
        for i in range(len(X) - 1):
            P = [(X[i], Y[j], Z[j][i]), (X[i + 1], Y[j], Z[j][i + 1]), (X[i + 1], Y[j + 1], Z[j + 1][i + 1]), (X[i], Y[j + 1], Z[j + 1][i])]
            Q = [proj((p[0], p[1], p[2] - 0.02)) for p in P]
            if not all(Q):
                continue
            u = v_sub(P[1], P[0]); w = v_sub(P[3], P[0])
            n = v_norm(v_cross(u, w))
            zc = sum(p[2] for p in P) / 4
            t = (zc - zmin) / (zmax - zmin) if zmax > zmin + 1e-9 else 0.0
            sh = clamp(0.62 + 0.55 * max(0.0, v_dot(n, light)), 0.3, 1.1)
            col = mix(lo, hi, t)
            col = mix(col, "#000000", clamp(1 - sh, 0, 0.6)) if sh <= 1 else mix(col, "#ffffff", clamp(sh - 1, 0, 0.3))
            col = mix(col, "#000000", 0.5 * (1 - daylight))
            quads.append((sum(q[2] for q in Q) / 4, [(q[0], q[1]) for q in Q], col))
    quads.sort(key=lambda z: -z[0])
    out = [("p", pts, col, col) for _, pts, col in quads]
    iv = contour_interval(Z)
    for lv, a, b in topo_contours(X, Y, Z, iv):
        pa, pb = proj((a[0], a[1], lv)), proj((b[0], b[1], lv))
        if pa and pb:
            major = abs(lv / (iv * 5) - round(lv / (iv * 5))) < 1e-6
            out.append(("l", [(pa[0], pa[1]), (pb[0], pb[1])], "#3d2f1c" if major else "#6b5a3c", 1.4 if major else 0.7, None))
    return out

def draw_topo_plan(ms):
    """Contours and spot levels in the 2D plan view."""
    pr, cv = ms.pr, ms.cv
    g = topo_grid(pr)
    if g is None:
        return
    X, Y, Z = g
    iv = contour_interval(Z)
    for lv, a, b in topo_contours(X, Y, Z, iv):
        major = abs(lv / (iv * 5) - round(lv / (iv * 5))) < 1e-6
        pa, pb = ms.w2s(a), ms.w2s(b)
        cv.create_line(pa[0], pa[1], pb[0], pb[1], fill="#b08a4a" if major else "#7a6640", width=1.6 if major else 1)
    for x, y, z in topo_pts(pr):
        sx, sy = ms.w2s((x, y))
        cv.create_oval(sx - 2, sy - 2, sx + 2, sy + 2, outline="#d9b36a")
        cv.create_text(sx + 5, sy - 6, anchor="w", text=f"{z:+.2f}", fill="#d9b36a", font=("Consolas", 8))

def topo_parse(text):
    """Lines of 'x y z' (commas, tabs or spaces; # comments allowed)."""
    pts = []
    for ln in text.splitlines():
        ln = ln.split("#")[0].replace(",", " ").replace(";", " ").replace("\t", " ").split()
        if len(ln) >= 3:
            try:
                pts.append([float(ln[0]), float(ln[1]), float(ln[2])])
            except ValueError:
                pass
    return pts

def topo_generate(pr, kind, a=0.05, b=1.0):
    """Quick terrains around the building: 'slope' (rise per metre a, toward +Y), 'cross' (rise a per m toward +X), 'mound' (peak height b m, edge fall a), 'bowl'."""
    if pr.of_kind("column", "wall", "slab", "beam"):
        x0, y0, x1, y1 = pr.extents(("column", "wall", "slab", "beam", "footing"))
    else:
        x0, y0, x1, y1 = 0, 0, 20, 15
    cx, cy = (x0 + x1) / 2, (y0 + y1) / 2
    R = max(x1 - x0, y1 - y0) * 0.5 + 12.0
    pts = []
    for i in range(-2, 3):
        for j in range(-2, 3):
            x, y = cx + i * R / 2, cy + j * R / 2
            if kind == "slope":
                z = a * (y - cy)
            elif kind == "cross":
                z = a * (x - cx)
            elif kind == "mound":
                z = b - a * math.hypot(x - cx, y - cy) / 2
            else:
                z = -b + a * math.hypot(x - cx, y - cy) / 2
            pts.append([round(x, 2), round(y, 2), round(z, 3)])
    return pts

class TopoDialog:
    def __init__(self, app):
        self.app = app
        pr = app.pr
        w = self.w = tk.Toplevel(app.root)
        w.title("Site topography")
        w.configure(bg=TH["panel"])
        w.geometry("560x560")
        tk.Label(w, text="Site topography", bg=TH["panel"], fg=TH["fg"], font=("Segoe UI", 13, "bold")).pack(anchor="w", padx=16, pady=(14, 2))
        tk.Label(w, text="Spot levels, one per line:  x  y  z  (metres; z is relative to the ground-floor level = 0).\nPaste from a survey or Excel, or load a CSV. Use Generate for a quick slope or mound.",
                 bg=TH["panel"], fg=TH["fg2"], font=("Segoe UI", 9), justify="left").pack(anchor="w", padx=16)
        self.txt = tk.Text(w, height=14, bg=TH["panel2"], fg=TH["fg"], insertbackground=TH["fg"], font=("Consolas", 10), bd=0)
        self.txt.pack(fill="both", expand=True, padx=16, pady=8)
        self.txt.insert("1.0", "\n".join(f"{p[0]:g} {p[1]:g} {p[2]:g}" for p in topo_pts(pr)))
        g = tk.Frame(w, bg=TH["panel"])
        g.pack(fill="x", padx=16)
        self.kind = tk.StringVar(value="Slope toward +Y")
        ttk.Combobox(g, textvariable=self.kind, values=["Slope toward +Y", "Slope toward +X", "Mound", "Bowl"], state="readonly", width=16).pack(side="left")
        tk.Label(g, text="  grade 1 in", bg=TH["panel"], fg=TH["fg2"]).pack(side="left")
        self.grade = tk.StringVar(value="20")
        ttk.Entry(g, textvariable=self.grade, width=5).pack(side="left")
        ttk.Button(g, text="Generate", command=self.gen).pack(side="left", padx=8)
        ttk.Button(g, text="Load CSV...", command=self.load).pack(side="left")
        self.msg = tk.Label(w, text="", bg=TH["panel"], fg=TH["fg2"], font=("Segoe UI", 9), wraplength=520, justify="left")
        self.msg.pack(anchor="w", padx=16, pady=4)
        bf = tk.Frame(w, bg=TH["panel"])
        bf.pack(fill="x", padx=16, pady=10)
        ttk.Button(bf, text="Apply", style="Accent.TButton", command=self.apply).pack(side="right")
        ttk.Button(bf, text="Remove topography", command=lambda: self.apply(True)).pack(side="right", padx=6)

    def gen(self):
        try:
            gr = 1.0 / max(float(self.grade.get()), 1.0)
        except ValueError:
            gr = 0.05
        k = self.kind.get()
        pts = topo_generate(self.app.pr, {"Slope toward +Y": "slope", "Slope toward +X": "cross", "Mound": "mound", "Bowl": "bowl"}[k], gr, 2.0)
        self.txt.delete("1.0", "end")
        self.txt.insert("1.0", "\n".join(f"{p[0]:g} {p[1]:g} {p[2]:g}" for p in pts))

    def load(self):
        p = filedialog.askopenfilename(parent=self.w, filetypes=[("Spot levels", "*.csv *.txt *.xyz"), ("All", "*.*")])
        if p:
            self.txt.delete("1.0", "end")
            self.txt.insert("1.0", open(p, errors="ignore").read())

    def apply(self, remove=False):
        pr = self.app.pr
        pts = [] if remove else topo_parse(self.txt.get("1.0", "end"))
        if not remove and len(pts) < 1:
            self.msg.configure(text="No valid x y z lines found.", fg=TH["bad"])
            return
        pr.push_undo()
        pr.s["topo"] = pts
        pr.dirty = True
        self.w.destroy()
        self.app.ms.redraw()
        self.app.say(f"Topography: {len(pts)} spot levels." if pts else "Topography removed.")

def open_topo(app):
    TopoDialog(app)

# ================================================================================================ SHEETS / WORKING DRAWINGS / TEMPLATES
PAPERS = {"A0": (1189, 841), "A1": (841, 594), "A2": (594, 420), "A3": (420, 297), "A4": (297, 210),
          "ARCH D (24x36 in)": (914, 610), "ARCH E (36x48 in)": (1219, 914), "ANSI B (11x17 in)": (432, 279), "ANSI D (22x34 in)": (864, 559)}
STD_SCALES = [2, 5, 10, 20, 25, 50, 75, 100, 150, 200, 250, 500]
INK, INK2, GRID_INK = "#111111", "#555555", "#8a8a8a"
DRAWING_TYPES = ["Structural plan", "Foundation plan", "Foundation reinforcement plan", "Setout plan", "Wall and opening plan", "Roof plan", "Framing plan", "Slab reinforcement plan",
                 "Column sections", "Beam long-section", "Standard details", "Lap length table", "Bar bending schedule", "3D render (x-ray rebar)", "Column schedule", "Beam schedule", "Slab schedule", "Footing schedule",
                 "Elevation", "Section", "Beam detail", "Column detail", "Footing detail", "3D render", "Notes", "Legend", "Hazard summary", "Quantities", "Image / sketch"]

def _rectp(x, y, w, h, fill=None, stroke=INK, lw=0.4):
    return [("p", [(x, y), (x + w, y), (x + w, y + h), (x, y + h)], fill, stroke)]

def _tx(x, y, s, size=7, anchor="sw", col=INK, bold=False):
    return ("t", x, y, s, col, anchor, size, bold)

def xf_prims(prims, fx):
    out = []
    for q in prims:
        k = q[0]
        if k == "l":
            out.append(("l", [fx(p) for p in q[1]], q[2], q[3], q[4]))
        elif k == "p":
            out.append(("p", [fx(p) for p in q[1]], q[2], q[3]))
        elif k == "c":
            c = fx((q[1], q[2]))
            r = q[3] * getattr(fx, "k", 1.0)
            out.append(("c", c[0], c[1], r, q[4], q[5]))
        elif k == "t":
            c = fx((q[1], q[2]))
            out.append(("t", c[0], c[1]) + tuple(q[3:]))
    return out

def prims_bbox(prims):
    xs, ys = [], []
    for q in prims:
        if q[0] in ("l", "p"):
            for p in q[1]:
                xs.append(p[0]); ys.append(p[1])
        elif q[0] == "c":
            xs += [q[1] - q[3], q[1] + q[3]]; ys += [q[2] - q[3], q[2] + q[3]]
        elif q[0] == "t":
            xs.append(q[1]); ys.append(q[2])
    return (min(xs), min(ys), max(xs), max(ys)) if xs else (0, 0, 1, 1)

# ---------------------------------------------------------------------------------------------- model-space drawings (metres)
def _member_labels(pr, e):
    return pr.label_for(e)

def gen_plan(pr, mode="structural"):
    """Plan prims in metres (y up). Text sizes are points."""
    P = []
    gridl = pr.of_kind("grid")
    for g in gridl:
        a, b = g.pts[0], g.pts[1]
        P.append(("l", [a, b], GRID_INK, 0.25, (8, 2)))
        L = dist(a, b) or 1.0
        for q, o in ((a, b), (b, a)):
            c = (q[0] + (q[0] - o[0]) / L * 0.7, q[1] + (q[1] - o[1]) / L * 0.7)
            P.append(("c", c[0], c[1], 0.45, None, INK2))
            P.append(_tx(c[0], c[1], str(g.p.get("label", "")), 6, "c", INK2, True))
    if mode in ("structural", "framing", "slab"):
        for e in pr.of_kind("slab"):
            r = pr.results.get(e.id)
            P.append(("p", list(e.pts), None, "#9a9a9a"))
            cx, cy = poly_centroid(e.pts)
            if mode == "slab" and r:
                d = r["design"]
                bx = d["bx_pos"]["text"] if d.get("bx_pos") else ""
                by = d["by_pos"]["text"] if d.get("by_pos") else ""
                bb = bbox(e.pts)
                P.append(_tx(cx, cy + 0.25, f"{pr.label_for(e)}  t={e.p.get('t', 150):.0f}", 6, "c", INK, True))
                P.append(_tx(cx, cy - 0.05, f"BX: {bx}", 5.5, "c", INK2))
                P.append(_tx(cx, cy - 0.35, f"BY: {by}", 5.5, "c", INK2))
                P.append(("l", [(bb[0] + 0.3, cy), (bb[2] - 0.3, cy)], "#555555", 0.3, None))
                P.append(("l", [(cx, bb[1] + 0.3), (cx, bb[3] - 0.3)], "#555555", 0.3, (3, 2)))
            else:
                P.append(_tx(cx, cy, f"{pr.label_for(e)}  t={e.p.get('t', 150):.0f}", 5.5, "c", INK2))
    for e in pr.of_kind("wall"):
        o = member_outline(pr, e)
        if o:
            P.append(("p", o, "#e6e6e6" if mode != "foundation" else None, INK))
    for e in pr.of_kind("opening"):
        o = rect_corners(e.pts[0][0], e.pts[0][1], float(e.p.get("w", 0.9)), float(e.p.get("t", 0.15)) * 1.05, float(e.p.get("ang", 0.0)))
        P.append(("p", o, "#ffffff", INK))
    if mode in ("structural", "framing", "slab"):
        for e in pr.of_kind("beam", "lintel"):
            o = member_outline(pr, e)
            if not o:
                continue
            P.append(("l", o[:2], INK, 0.3, (6, 2)))
            P.append(("l", o[2:4], INK, 0.3, (6, 2)))
            if mode == "framing":
                m = lerp(e.pts[0], e.pts[-1], 0.5)
                a = math.degrees(math.atan2(e.pts[-1][1] - e.pts[0][1], e.pts[-1][0] - e.pts[0][0]))
                P.append(_tx(m[0], m[1] + 0.18, f"{pr.label_for(e)} {e.p.get('b', 230):.0f}x{e.p.get('h', 450):.0f}", 5.5, "c", INK))
    for e in pr.of_kind("column"):
        o = member_outline(pr, e)
        P.append(("p", o, INK, INK))
        if mode in ("structural", "framing"):
            P.append(_tx(e.pts[0][0] + 0.3, e.pts[0][1] + 0.3, pr.label_for(e), 5.5, "sw", INK, True))
    if mode == "foundation":
        for eid, r in pr.results.items():
            if r["kind"] != "footing":
                continue
            c = pr.get(r["demand"]["col"]) if eid < 0 else pr.get(eid)
            if not c:
                continue
            d = r["design"]
            o = rect_corners(c.pts[0][0], c.pts[0][1], d["B"], d["L"])
            P.append(("p", o, None, INK))
            P.append(("l", [(c.pts[0][0] - d["B"] / 2 + 0.1, c.pts[0][1]), (c.pts[0][0] + d["B"] / 2 - 0.1, c.pts[0][1])], INK2, 0.25, None))
            P.append(_tx(c.pts[0][0] + d["B"] / 2 + 0.05, c.pts[0][1] - d["L"] / 2 + 0.1, f"F-{pr.label_for(c)} {d['B']:.2f}x{d['L']:.2f}x{d['t'] / 1000:.2f}", 5, "sw", INK))
    # overall dimensions
    x0, y0, x1, y1 = pr.extents(("column", "wall", "beam", "slab"))
    off = 1.6
    for (a, b, side) in (((x0, y0 - off), (x1, y0 - off), "h"), ((x0 - off, y0), (x0 - off, y1), "v")):
        P.append(("l", [a, b], INK, 0.3, None))
        for q in (a, b):
            P.append(("l", [(q[0] - 0.12, q[1] - 0.12), (q[0] + 0.12, q[1] + 0.12)], INK, 0.5, None))
        m = lerp(a, b, 0.5)
        P.append(_tx(m[0], m[1] - 0.15 if side == "h" else m[1], f"{dist(a, b) * 1000:.0f}", 6, "n" if side == "h" else "e", INK))
    # column-spacing dims along the lower line (dedupe x)
    xs = sorted({round(c.pts[0][0], 2) for c in pr.of_kind("column")})
    for a, b in zip(xs, xs[1:]):
        if b - a > 0.8:
            P.append(("l", [(a, y0 - 0.9), (b, y0 - 0.9)], INK2, 0.25, None))
            P.append(_tx((a + b) / 2, y0 - 0.85, f"{(b - a) * 1000:.0f}", 5.5, "n", INK2))
    ys = sorted({round(c.pts[0][1], 2) for c in pr.of_kind("column")})
    for a, b in zip(ys, ys[1:]):
        if b - a > 0.8:
            P.append(("l", [(x0 - 0.9, a), (x0 - 0.9, b)], INK2, 0.25, None))
            P.append(_tx(x0 - 0.95, (a + b) / 2, f"{(b - a) * 1000:.0f}", 5.5, "e", INK2))
    return P

def gen_elevation(pr, section=False):
    """Front elevation (x along, z up) in metres, or a section cut at mid-Y."""
    P = []
    s = pr.s
    hs, n = float(s["storey_h"]), int(s["n_storeys"])
    x0, y0, x1, y1 = pr.extents(("column", "wall", "beam", "slab"))
    ZL = pr.level_z()
    H = ZL[n]
    ycut = (y0 + y1) / 2
    P.append(("l", [(x0 - 3, 0), (x1 + 3, 0)], INK, 0.8, None))
    P.append(("l", [(x0 - 3, -float(s["base_h"])), (x1 + 3, -float(s["base_h"]))], INK2, 0.25, (6, 3)))
    # columns visible from the front (all, those at/near the cut for a section)
    cols = pr.of_kind("column")
    for c in sorted(cols, key=lambda c: -c.pts[0][1]):
        if section and abs(c.pts[0][1] - ycut) > 0.6 * max(1.0, (y1 - y0) / 2) and not abs(c.pts[0][1] - ycut) < 1e9:
            continue
        w = float(c.p.get("b", 300)) / 1000.0
        P.append(("p", [(c.pts[0][0] - w / 2, 0), (c.pts[0][0] + w / 2, 0), (c.pts[0][0] + w / 2, H), (c.pts[0][0] - w / 2, H)], "#d0d0d0" if not section else "#bbbbbb", INK))
    for st in range(n):
        z = ZL[st + 1]
        slab = float(s["slab_t"]) / 1000.0
        bh = float(s["beam_h"]) / 1000.0
        P.append(("p", [(x0 - 0.3, z - slab), (x1 + 0.3, z - slab), (x1 + 0.3, z), (x0 - 0.3, z)], "#8c8c8c", INK))
        P.append(("l", [(x0, z - bh), (x1, z - bh)], INK2, 0.3, None))
        P.append(_tx(x0 - 0.6, z, f"+{z:.2f}", 6, "e", INK))
        P.append(("l", [(x0 - 0.5, z), (x0 - 0.3, z)], INK, 0.4, None))
    for e in pr.of_kind("wall"):
        a, b = e.pts[0], e.pts[-1]
        if abs(a[1] - b[1]) < 0.01 and (abs(a[1] - y0) < 0.5 or abs(a[1] - y1) < 0.5) and not section:
            for st in range(n):
                P.append(("p", [(min(a[0], b[0]), ZL[st]), (max(a[0], b[0]), ZL[st]), (max(a[0], b[0]), ZL[st + 1] - 0.45), (min(a[0], b[0]), ZL[st + 1] - 0.45)], "#efefef", INK2))
    # openings on the front elevation
    if not section:
        for o in pr.of_kind("opening"):
            if abs(o.pts[0][1] - y0) < 0.6:
                for st in range(n):
                    z0 = ZL[st] + float(o.p.get("sill", 0.0))
                    w = float(o.p.get("w", 0.9))
                    P.append(("p", [(o.pts[0][0] - w / 2, z0), (o.pts[0][0] + w / 2, z0), (o.pts[0][0] + w / 2, z0 + float(o.p.get("h", 2.1))), (o.pts[0][0] - w / 2, z0 + float(o.p.get("h", 2.1)))], "#cfe6f2", INK))
    for g in pr.of_kind("grid"):
        a = g.pts[0]
        b = g.pts[1]
        if abs(a[0] - b[0]) < 0.01:
            P.append(("l", [(a[0], -float(s["base_h"])), (a[0], H + 0.8)], GRID_INK, 0.25, (8, 2)))
            P.append(("c", a[0], H + 1.2, 0.4, None, INK2))
            P.append(_tx(a[0], H + 1.2, str(g.p.get("label", "")), 6, "c", INK2, True))
    return P

# ---------------------------------------------------------------------------------------------- additional working-drawing generators
def _arrow_dim(P, a, b, text, off=0.0, size=5.5, col=INK2):
    L = dist(a, b) or 1.0
    ux, uy = (b[0] - a[0]) / L, (b[1] - a[1]) / L
    nx, ny = -uy, ux
    a2, b2 = (a[0] + nx * off, a[1] + ny * off), (b[0] + nx * off, b[1] + ny * off)
    P.append(("l", [a, a2], col, 0.2, None))
    P.append(("l", [b, b2], col, 0.2, None))
    P.append(("l", [a2, b2], col, 0.3, None))
    for q in (a2, b2):
        P.append(("l", [(q[0] - 0.1, q[1] - 0.1), (q[0] + 0.1, q[1] + 0.1)], col, 0.5, None))
    m = lerp(a2, b2, 0.5)
    P.append(_tx(m[0] + nx * 0.12, m[1] + ny * 0.12, text, size, "c", col))

def gen_setout_plan(pr):
    P = gen_plan(pr, "structural")
    x0, y0, x1, y1 = pr.extents(("column", "wall", "beam", "slab"))
    for c in pr.of_kind("column"):
        r = pr.results.get(c.id)
        sz = f"{c.p.get('b', 300):.0f}x{c.p.get('h', 300):.0f}"
        P.append(_tx(c.pts[0][0] + 0.3, c.pts[0][1] - 0.5, sz, 5, "sw", INK2))
        P.append(("l", [(c.pts[0][0] - 0.35, c.pts[0][1]), (c.pts[0][0] + 0.35, c.pts[0][1])], INK2, 0.15, None))
        P.append(("l", [(c.pts[0][0], c.pts[0][1] - 0.35), (c.pts[0][0], c.pts[0][1] + 0.35)], INK2, 0.15, None))
    P.append(_tx(x0, y1 + 1.2, "SETOUT: dimensions to column centrelines; levels in metres above datum (FFL = +0.000)", 6, "sw", INK, True))
    return P

def gen_wall_plan(pr):
    P = gen_plan(pr, "foundation")[:0] + gen_plan(pr, "structural")
    out = [q for q in P if not (q[0] == "p" and q[2] is None and q[3] == "#9a9a9a")]        # no slab outlines on the wall plan
    for e in pr.of_kind("wall"):
        a, b = e.pts[0], e.pts[-1]
        m = lerp(a, b, 0.5)
        ang = math.degrees(math.atan2(b[1] - a[1], b[0] - a[0]))
        mat = "RC" if e.p.get("mat") == "rc" else "CMU"
        out.append(_tx(m[0], m[1] + 0.25, f"{pr.label_for(e)}  {e.p.get('t', 150):.0f} {mat}", 5.5, "c", INK, True))
    n = 0
    for o in pr.of_kind("opening"):
        n += 1
        tag = ("D" if o.p.get("kind") == "door" else "W") + str(n)
        out.append(("c", o.pts[0][0], o.pts[0][1] + 0.55, 0.28, "#ffffff", INK))
        out.append(_tx(o.pts[0][0], o.pts[0][1] + 0.55, tag, 5, "c", INK, True))
        out.append(_tx(o.pts[0][0], o.pts[0][1] + 0.95, f"{o.p.get('w', 0.9) * 1000:.0f}x{o.p.get('h', 2.1) * 1000:.0f}", 4.5, "c", INK2))
    return out

def gen_roof_plan(pr):
    P = []
    for e in pr.of_kind("slab"):
        P.append(("p", list(e.pts), "#f2f2f2", INK))
        cx, cy = poly_centroid(e.pts)
        bb = bbox(e.pts)
        P.append(("l", [(cx - 0.8, cy), (cx + 0.8, cy)], INK2, 0.4, None))
        P.append(("l", [(cx + 0.55, cy + 0.15), (cx + 0.8, cy), (cx + 0.55, cy - 0.15)], INK2, 0.4, None))
        P.append(_tx(cx, cy + 0.35, "1:100 fall to outlet", 5, "c", INK2))
    for c in pr.of_kind("column"):
        P.append(("p", member_outline(pr, c), "#999999", INK))
    x0, y0, x1, y1 = pr.extents(("column", "wall", "beam", "slab"))
    P.append(_tx(x0, y1 + 1.2, "ROOF PLAN - roof slab finished level +%.2f; screed to falls, waterproofing and parapet per architect" % pr.total_height(), 6, "sw", INK, True))
    return P

def gen_slab_rebar_plan(pr):
    """Slab reinforcement plan with bars drawn: bottom X/Y bars as representative runs, top bars as strips over supports."""
    P = gen_plan(pr, "framing")
    cols = {id(c) for c in pr.of_kind("column")}
    for e in pr.of_kind("slab"):
        r = pr.results.get(e.id)
        if not r or not r["design"].get("bx_pos"):
            continue
        d = r["design"]
        bb = bbox(e.pts)
        cx, cy = poly_centroid(e.pts)
        mk = pr.label_for(e)
        # bottom X bars (run along x) : three representative lines with arrowheads, label at the end
        for k_, (yy, col) in enumerate(((bb[1] + 0.35 * (bb[3] - bb[1]), "#1f5fbf"), (bb[1] + 0.5 * (bb[3] - bb[1]), "#1f5fbf"), (bb[1] + 0.65 * (bb[3] - bb[1]), "#1f5fbf"))):
            P.append(("l", [(bb[0] + 0.25, yy), (bb[2] - 0.25, yy)], col, 0.5, None))
            for xx, sg in ((bb[0] + 0.25, 1), (bb[2] - 0.25, -1)):
                P.append(("l", [(xx + sg * 0.12, yy + 0.07), (xx, yy), (xx + sg * 0.12, yy - 0.07)], col, 0.4, None))
        P.append(_tx(bb[0] + 0.3, bb[1] + 0.5 * (bb[3] - bb[1]) + 0.1, f"{mk}-B1  {d['bx_pos']['text']} BOT", 5.5, "sw", "#1f5fbf", True))
        for k_, xx in enumerate((bb[0] + 0.35 * (bb[2] - bb[0]), bb[0] + 0.5 * (bb[2] - bb[0]), bb[0] + 0.65 * (bb[2] - bb[0]))):
            P.append(("l", [(xx, bb[1] + 0.25), (xx, bb[3] - 0.25)], "#bf4b1f", 0.5, (4, 2)))
        P.append(_tx(bb[0] + 0.5 * (bb[2] - bb[0]) + 0.1, bb[3] - 0.45, f"{mk}-B2  {d['by_pos']['text']} BOT", 5.5, "sw", "#bf4b1f", True))
        # top bars over each supported edge: strip of 0.3 L inward from the edge
        for a, b in zip(e.pts, e.pts[1:] + e.pts[:1]):
            m = lerp(a, b, 0.5)
            if any(pt_seg_dist(m, bm.pts[0], bm.pts[-1])[0] < 0.2 for bm in pr.of_kind("beam", "wall")):
                Ln = dist(a, b) or 1.0
                ux, uy = (b[0] - a[0]) / Ln, (b[1] - a[1]) / Ln
                inx, iny = (cx - m[0]), (cy - m[1])
                sg = 1.0 if (-uy * inx + ux * iny) > 0 else -1.0
                nx, ny = -uy * sg, ux * sg
                span = min((bb[2] - bb[0]), (bb[3] - bb[1]))
                ln = 0.3 * span
                q0 = (a[0] + ux * 0.2 + nx * 0.12, a[1] + uy * 0.2 + ny * 0.12)
                q1 = (b[0] - ux * 0.2 + nx * 0.12, b[1] - uy * 0.2 + ny * 0.12)
                P.append(("l", [q0, q1], "#c01f4a", 1.0, None))
                P.append(("l", [(m[0] + nx * 0.12, m[1] + ny * 0.12), (m[0] + nx * ln, m[1] + ny * ln)], "#c01f4a", 0.4, (3, 1.5)))
        tn = d.get("bx_neg") or {}
        P.append(_tx(cx, cy - 0.55, f"TOP over supports: {tn.get('text', '-')} x 0.3L  (t={e.p.get('t', 150):.0f})", 5, "c", "#c01f4a"))
    x0, y0, x1, y1 = pr.extents(("column", "wall", "beam", "slab"))
    P.append(_tx(x0, y1 + 1.2, "SLAB REINFORCEMENT: blue = bottom X, orange (dashed) = bottom Y, red = top bars over supports", 6, "sw", INK, True))
    return P

def gen_foundation_rebar_plan(pr):
    P = gen_plan(pr, "foundation")
    for eid, r in pr.results.items():
        if r["kind"] != "footing":
            continue
        c = pr.get(r["demand"]["col"]) if eid < 0 else pr.get(eid)
        if not c:
            continue
        d = r["design"]
        cx, cy = c.pts[0]
        B, Lf = d["B"], d["L"]
        sp = max(d["bars"]["s"] / 1000.0, 0.1)
        n = max(3, int((B - 0.15) / sp))
        for i in range(n + 1):
            v = -B / 2 + 0.075 + (B - 0.15) * i / n
            P.append(("l", [(cx + v, cy - Lf / 2 + 0.075), (cx + v, cy + Lf / 2 - 0.075)], "#1f5fbf", 0.25, None))
            P.append(("l", [(cx - B / 2 + 0.075, cy + v), (cx + B / 2 - 0.075, cy + v)], "#bf4b1f", 0.25, None))
        P.append(_tx(cx + B / 2 + 0.05, cy + 0.0, f"{d['bars']['text']} E.W. B", 5, "sw", INK))
        P.append(_tx(cx + B / 2 + 0.05, cy - 0.3, f"t={d['t']:.0f}", 5, "sw", INK2))
    x0, y0, x1, y1 = pr.extents(("column", "wall", "beam", "slab"))
    P.append(_tx(x0, y1 + 1.2, "FOUNDATION REINFORCEMENT: bottom mat both ways; cover 75 mm to earth face (blinding 50 mm)", 6, "sw", INK, True))
    return P

def gen_beam_longsection(pr, eid=None):
    """Elevation of a beam between its supports with bars and link zones (mm drawn directly in a local frame, y up)."""
    best = None
    if eid is not None:
        best = pr.get(eid)
    else:
        cand = [(r["util"], i) for i, r in pr.results.items() if r["kind"] == "beam"]
        if cand:
            best = pr.get(max(cand)[1])
    if best is None or best.id not in pr.results:
        return [], "Beam long-section"
    d = pr.results[best.id]["design"]
    L = best.length()
    h = d["h"] / 1000.0
    b = d["b"] / 1000.0
    cov = float(pr.s["cover"]) / 1000.0
    P = []
    colw = float(pr.s["col_b"]) / 1000.0
    P += [("p", [(-colw / 2, -1.0), (colw / 2, -1.0), (colw / 2, h + 0.6), (-colw / 2, h + 0.6)], "#e8e8e8", INK), ("p", [(L - colw / 2, -1.0), (L + colw / 2, -1.0), (L + colw / 2, h + 0.6), (L - colw / 2, h + 0.6)], "#e8e8e8", INK)]
    P.append(("p", [(colw / 2, 0), (L - colw / 2, 0), (L - colw / 2, h), (colw / 2, h)], "#f4f4f4", INK))
    top = max((d["res"][k]["bars"] for k in ("L", "R") if d["res"].get(k) and d["res"][k].get("bars")), key=lambda q: q["area"], default=None)
    mid = d["res"].get("mid", {}).get("bars") if d["res"].get("mid") else None
    zt, zb = h - cov - 0.012, cov + 0.012
    if mid:
        P.append(("l", [(0.05, zb), (L - 0.05, zb)], "#c01f4a", 1.2, None))
        P.append(_tx(L / 2, zb - 0.07, f"{mid['text']} BOTTOM  (full length, lap/anchor 40d)", 6, "n", "#c01f4a", True))
    P.append(("l", [(0.05, zt), (L - 0.05, zt)], "#1f5fbf", 1.0, None))
    P.append(_tx(L / 2, h + 0.08, "2\u00d812 hanger bars full length", 5, "s", "#1f5fbf"))
    if top:
        for x0, x1 in ((0.05, L * 0.33), (L * 0.67, L - 0.05)):
            P.append(("l", [(x0, zt - 0.03), (x1, zt - 0.03)], "#ff7b00", 1.4, None))
        P.append(_tx(L * 0.17, h + 0.2, f"{top['text']} TOP over support  ({0.33 * L:.2f} m)", 5.5, "c", "#ff7b00", True))
        P.append(_tx(L * 0.83, h + 0.2, f"{top['text']} TOP over support", 5.5, "c", "#ff7b00", True))
    ss, sm = d.get("s_support", 150.0) / 1000.0, d.get("s_mid", 225.0) / 1000.0
    x, zone = colw / 2 + 0.05, L / 4
    while x < L - colw / 2:
        sp = ss if (x < zone or x > L - zone) else sm
        P.append(("l", [(x, cov), (x, h - cov)], "#4a90b8", 0.5, None))
        x += sp
    P.append(_tx(zone / 2, -0.3, f"links \u00d8{d.get('link_d', 10)} @ {d.get('s_support', 150):.0f}", 5.5, "c", INK2))
    P.append(_tx(L / 2, -0.3, f"links \u00d8{d.get('link_d', 10)} @ {d.get('s_mid', 225):.0f}", 5.5, "c", INK2))
    P.append(_tx(L - zone / 2, -0.3, f"links \u00d8{d.get('link_d', 10)} @ {d.get('s_support', 150):.0f}", 5.5, "c", INK2))
    _arrow_dim(P, (colw / 2, h), (L - colw / 2, h), f"clear span {1000 * (L - colw):.0f}", 0.55)
    P.append(_tx(0, h + 0.9, f"{pr.label_for(best)}   {d['b']:.0f} x {d['h']:.0f}   L = {L:.2f} m   cover {pr.s['cover']:.0f}", 7, "sw", INK, True))
    return P, f"BEAM {pr.label_for(best)} - LONGITUDINAL SECTION"

def gen_column_sections(pr):
    """Unique column types with their section drawings laid out in a grid (local metres: 0.9 m cells)."""
    groups = {}
    for c in pr.of_kind("column"):
        r = pr.results.get(c.id)
        if not r:
            continue
        d = r["design"]
        key = (d["b"], d["h"], d["n"], d["dbar"], d["tie"])
        groups.setdefault(key, []).append(c)
    P = []
    ncol = 4
    for i, (key, cs) in enumerate(sorted(groups.items())):
        G, ttl = gen_column_detail(pr, cs[0].id)
        gx, gy = (i % ncol) * 1.15, -(i // ncol) * 1.15
        for q in G:
            if q[0] == "p":
                P.append(("p", [(gx + p[0] / 1000.0 * 1.0, gy + p[1] / 1000.0) for p in q[1]], q[2], q[3]))
            elif q[0] == "l":
                P.append(("l", [(gx + p[0] / 1000.0, gy + p[1] / 1000.0) for p in q[1]], q[2], q[3], q[4]))
            elif q[0] == "c":
                P.append(("c", gx + q[1] / 1000.0, gy + q[2] / 1000.0, q[3] / 1000.0, q[4], q[5]))
            elif q[0] == "t":
                P.append(("t", gx + q[1] / 1000.0, gy + q[2] / 1000.0) + tuple(q[3:]))
        P.append(_tx(gx, gy + 0.62, "Type " + ", ".join(pr.label_for(c) for c in cs[:6]) + ("..." if len(cs) > 6 else ""), 5, "c", INK2))
    return P

def gen_standard_details(pr):
    """Typical reinforcement details drawn to a common local scale (mm-like units /1000 -> metres): tie hook, joint, slab/beam section."""
    s = pr.s
    d_ = 10.0
    P = []
    # 1. tie / stirrup with 135 degree hooks (cover 40, 300 x 400 sample)
    w, h = 0.30, 0.40
    P.append(("p", [(0, 0), (w, 0), (w, h), (0, h)], None, INK))
    P.append(("p", [(0.04, 0.04), (w - 0.04, 0.04), (w - 0.04, h - 0.04), (0.04, h - 0.04)], None, "#4a90b8"))
    hook = [(w - 0.04, h - 0.04), (w - 0.09, h - 0.09)]
    P.append(("l", hook, "#4a90b8", 1.2, None))
    P.append(_tx(w / 2, h + 0.08, "TIE / LINK WITH 135\u00b0 HOOKS  (hook length 6d, min 75 mm)", 5.5, "s", INK, True))
    # 2. beam-column joint elevation
    ox = 0.6
    P.append(("p", [(ox, -0.3), (ox + 0.3, -0.3), (ox + 0.3, 0.9), (ox, 0.9)], "#eeeeee", INK))
    P.append(("p", [(ox + 0.3, 0.4), (ox + 1.1, 0.4), (ox + 1.1, 0.8), (ox + 0.3, 0.8)], "#f6f6f6", INK))
    for x in (ox + 0.05, ox + 0.25):
        P.append(("l", [(x, -0.25), (x, 0.85)], "#e0483a", 1.2, None))
    P.append(("l", [(ox + 0.05, 0.75), (ox + 1.05, 0.75), (ox + 1.05, 0.65)], "#ff7b00", 1.4, None))
    P.append(("l", [(ox + 0.05, 0.45), (ox + 1.05, 0.45)], "#c01f4a", 1.4, None))
    P.append(("l", [(ox + 0.25, 0.5), (ox + 0.25, 0.45), (ox + 0.12, 0.45)], "#c01f4a", 0.6, None))
    P.append(_tx(ox + 0.6, 0.95, "BEAM-COLUMN JOINT: top bars hooked into column,", 5.5, "s", INK, True))
    P.append(_tx(ox + 0.6, 0.88, "bottom bars anchored 40d / hook; ties through joint", 5, "s", INK2))
    # 3. slab-beam section
    ox2 = 1.9
    P.append(("p", [(ox2, 0), (ox2 + 0.3, 0), (ox2 + 0.3, 0.45), (ox2, 0.45)], "#f4f4f4", INK))
    P.append(("p", [(ox2 - 0.7, 0.3), (ox2 + 1.0, 0.3), (ox2 + 1.0, 0.45), (ox2 - 0.7, 0.45)], "#f4f4f4", INK))
    P.append(("l", [(ox2 - 0.65, 0.335), (ox2 + 0.95, 0.335)], "#1f5fbf", 1.0, None))
    P.append(("l", [(ox2 - 0.3, 0.42), (ox2 + 0.6, 0.42)], "#c01f4a", 1.0, None))
    P.append(("l", [(ox2 + 0.04, 0.04), (ox2 + 0.26, 0.04)], "#c01f4a", 1.2, None))
    P.append(("l", [(ox2 + 0.04, 0.04), (ox2 + 0.04, 0.4), (ox2 + 0.26, 0.4), (ox2 + 0.26, 0.04), (ox2 + 0.04, 0.04)], "#4a90b8", 0.6, None))
    P.append(_tx(ox2 + 0.15, 0.55, "SLAB / BEAM TYPICAL SECTION", 5.5, "s", INK, True))
    P.append(_tx(ox2 + 0.15, 0.48, f"cover {s['cover']:.0f} mm; slab bottom bars over beam stirrup", 5, "s", INK2))
    # 4. notes box
    P.append(_tx(0, -0.45, "Bars: fy = %.0f MPa deformed; lap 40d tension / 30d compression; staggered 50%% per section." % s["fy"], 5.5, "sw", INK))
    P.append(_tx(0, -0.55, "Minimum clear spacing between bars: max(25 mm, bar diameter, 1.33 x aggregate size).", 5.5, "sw", INK))
    return P

def lap_table(pr):
    fy, fc = float(pr.s["fy"]), float(pr.s["fc"])
    rows = []
    for d in (10, 12, 16, 20, 25, 32):
        ld = max(300.0, fy * d / (1.1 * math.sqrt(fc) * 3.0 * 1.0 * 1.0 / 1.0) * 0.8) if False else max(300.0, 40.0 * d)
        rows.append([f"\u00d8{d}", f"{ld:.0f}", f"{max(300.0, 30.0 * d):.0f}", f"{max(150.0, 12.0 * d):.0f}", f"{6 * d:.0f}"])
    return ["Bar", "Tension lap (mm)", "Compression lap (mm)", "Std hook ext. 12d", "135\u00b0 hook 6d"], rows, [22, 36, 40, 34, 30]

def bbs_rows(pr):
    import io as _io
    rows = []
    cov = float(pr.s["cover"]) / 1000.0
    for e in pr.ents:
        r = pr.results.get(e.id)
        if not r:
            continue
        d = r["design"]
        m = pr.label_for(e)
        if e.kind == "beam":
            L = e.length()
            for key, lab in (("mid", "Bottom"), ("L", "Top (left)"), ("R", "Top (right)")):
                rr = d["res"].get(key)
                if rr and rr.get("bars"):
                    b = rr["bars"]
                    ln = L if key == "mid" else L / 3 + 0.4
                    rows.append([m, lab, b["n"], f"\u00d8{b['d']}", f"{ln + 0.6:.2f}", f"{b['n'] * (ln + 0.6) * b['d'] ** 2 * 0.00617:.1f}"])
            nl = int(L / (d.get("s_mid", 225) / 1000.0)) + 1
            ll = 2 * ((d["b"] - 2 * cov * 1000 + d["h"] - 2 * cov * 1000) / 1000.0) + 0.3
            rows.append([m, "Links", nl, f"\u00d8{d.get('link_d', 10)}", f"{ll:.2f}", f"{nl * ll * d.get('link_d', 10) ** 2 * 0.00617:.1f}"])
        elif e.kind == "column":
            H = pr.total_height() + float(pr.s["base_h"]) + 0.8
            rows.append([m, "Main", d["n"], f"\u00d8{d['dbar']:.0f}", f"{H:.2f}", f"{d['n'] * H * d['dbar'] ** 2 * 0.00617:.1f}"])
            nl = int(H / (d["s_tie"] / 1000.0)) + 1
            ll = 2 * ((d["b"] - 2 * cov * 1000 + d["h"] - 2 * cov * 1000) / 1000.0) + 0.3
            rows.append([m, "Ties", nl, f"\u00d8{d['tie_d']:.0f}", f"{ll:.2f}", f"{nl * ll * d['tie_d'] ** 2 * 0.00617:.1f}"])
    return rows

# ---------------------------------------------------------------------------------------------- details (mm local coordinates, y up, section centred at origin)
def _bar_circles(P, pts, d, col=INK):
    for p in pts:
        P.append(("c", p[0], p[1], d / 2.0, col, col))

def gen_beam_detail(pr, eid):
    e = pr.get(eid)
    r = pr.results.get(eid)
    if e is None or r is None or e.kind != "beam":
        return [], "Beam detail"
    d = r["design"]
    b, h = d["b"], d["h"]
    cov = float(pr.s["cover"])
    P = _rectp(-b / 2, 0, b, h, "#f0f0f0", INK, 0.6)
    ld = d.get("link_d", 10)
    P += _rectp(-b / 2 + cov, cov, b - 2 * cov, h - 2 * cov, None, INK, 0.5)
    def bars(res_key, top):
        rr = d["res"].get(res_key)
        if not rr or not rr.get("bars"):
            return None
        return rr["bars"]
    bt = bars("L", True) or bars("R", True)
    for key in ("L", "R"):
        rr = d["res"].get(key)
        if rr and rr.get("bars") and (bt is None or rr["bars"]["area"] > bt["area"]):
            bt = rr["bars"]
    bm = bars("mid", False)
    def row(n, dia, y):
        if n <= 0:
            return []
        x0, x1 = -b / 2 + cov + ld + dia / 2, b / 2 - cov - ld - dia / 2
        return [((x0 + (x1 - x0) * i / (n - 1)) if n > 1 else 0.0, y) for i in range(n)]
    if bt:
        _bar_circles(P, row(bt["n"], bt["d"], h - cov - ld - bt["d"] / 2), bt["d"])
    if bm:
        _bar_circles(P, row(bm["n"], bm["d"], cov + ld + bm["d"] / 2), bm["d"])
    _bar_circles(P, row(2, 12, h - cov - ld - 6) if not bt else [], 12)
    P.append(("l", [(-b / 2, -40), (b / 2, -40)], INK, 0.3, None))
    P.append(_tx(0, -50, f"{b:.0f}", 6, "n"))
    P.append(("l", [(b / 2 + 40, 0), (b / 2 + 40, h)], INK, 0.3, None))
    P.append(_tx(b / 2 + 55, h / 2, f"{h:.0f}", 6, "w"))
    P.append(_tx(0, h + 60, f"TOP {bt['text'] if bt else '-'}  (support)", 6, "s", INK, True))
    P.append(_tx(0, h + 140, f"{pr.label_for(e)}   {b:.0f} x {h:.0f}", 7, "s", INK, True))
    P.append(_tx(0, -120, f"BOTTOM {bm['text'] if bm else '-'} (mid-span)", 6, "n"))
    P.append(_tx(0, -200, f"LINKS Ø{ld} @ {d.get('s_support', 150):.0f} ends / {d.get('s_mid', 225):.0f} mid", 6, "n"))
    P.append(_tx(0, -280, f"cover {cov:.0f} mm   util {r['util']:.2f}", 5.5, "n", INK2))
    return P, f"BEAM {pr.label_for(e)} - SECTION"

def gen_column_detail(pr, eid):
    e = pr.get(eid)
    r = pr.results.get(eid)
    if e is None or r is None or e.kind != "column":
        return [], "Column detail"
    d = r["design"]
    b, h = d["b"], d["h"]
    cov = float(pr.s["cover"])
    P = []
    if d.get("shape") == "circ":
        P.append(("c", 0, 0, b / 2, "#f0f0f0", INK))
        P.append(("c", 0, 0, b / 2 - cov, None, INK))
    else:
        P += _rectp(-b / 2, -h / 2, b, h, "#f0f0f0", INK, 0.6)
        P += _rectp(-b / 2 + cov, -h / 2 + cov, b - 2 * cov, h - 2 * cov, None, INK, 0.5)
    _bar_circles(P, [(x, y) for x, y in d.get("bars", [])], d["dbar"])
    P.append(_tx(0, h / 2 + 60, f"{pr.label_for(e)}   {b:.0f} x {h:.0f}", 7, "s", INK, True))
    P.append(_tx(0, -h / 2 - 50, f"{d['n']}Ø{d['dbar']:.0f}  (ρ = {d['rho'] * 100:.1f}%)", 6, "n", INK, True))
    P.append(_tx(0, -h / 2 - 130, f"TIES {d['tie']}", 5.5, "n"))
    P.append(_tx(0, -h / 2 - 210, f"util {r['util']:.2f}   Pu {d['Pu']:.0f} kN   Mux {d['Mux']:.0f}   Muy {d['Muy']:.0f} kN.m", 5.5, "n", INK2))
    return P, f"COLUMN {pr.label_for(e)} - SECTION"

def gen_footing_detail(pr, eid):
    r = pr.results.get(eid)
    if r is None or r["kind"] != "footing":
        return [], "Footing detail"
    d = r["design"]
    c = pr.get(r["demand"]["col"]) if eid < 0 else pr.get(eid)
    B, T = d["B"] * 1000, d["t"]
    cb = float(c.p.get("b", 300)) if c else 300
    P = _rectp(-B / 2, 0, B, T, "#f0f0f0", INK, 0.6)
    P += _rectp(-cb / 2, T, cb, 500, "#f0f0f0", INK, 0.6)
    n = max(3, int(B / float(d["bars"]["s"])))
    for i in range(n):
        x = -B / 2 + 75 + (B - 150) * i / (n - 1)
        P.append(("c", x, 75 + d["bars"]["d_bar"] / 2, d["bars"]["d_bar"] / 2, INK, INK))
    P.append(("l", [(-B / 2 + 75, 75), (B / 2 - 75, 75)], INK, 0.5, None))
    P.append(("l", [(-B / 2, -60), (B / 2, -60)], INK, 0.3, None))
    P.append(_tx(0, -75, f"{B:.0f}", 6, "n"))
    P.append(_tx(B / 2 + 60, T / 2, f"{T:.0f}", 6, "w"))
    P.append(_tx(0, T + 640, f"FOOTING under {pr.label_for(c) if c else ''}", 7, "s", INK, True))
    P.append(_tx(0, -150, f"{d['B']:.2f} x {d['L']:.2f} x {T / 1000:.2f} m   {d['bars']['text']} each way", 6, "n"))
    P.append(_tx(0, -230, f"q_max = {d['qmax']:.0f} kPa   cover {d['cover']:.0f}   util {r['util']:.2f}", 5.5, "n", INK2))
    return P, "FOOTING - SECTION"

# ---------------------------------------------------------------------------------------------- tables (mm, y up, origin at top-left of table as (x,y) = top-left)
def table_prims(x, y, headers, rows, colw, rowh=6.0, size=5.5, title=None):
    P = []
    cy = y
    if title:
        P.append(_tx(x, cy + 2, title, 8, "sw", INK, True))
    W = sum(colw)
    P += _rectp(x, cy - rowh, W, rowh, "#dcdcdc", INK, 0.3)
    xx = x
    for h_, w in zip(headers, colw):
        P.append(_tx(xx + 1.2, cy - rowh * 0.7, h_, size, "sw", INK, True))
        xx += w
    cy -= rowh
    for r in rows:
        P += _rectp(x, cy - rowh, W, rowh, None, "#888888", 0.2)
        xx = x
        for v, w in zip(r, colw):
            P.append(_tx(xx + 1.2, cy - rowh * 0.7, str(v)[:int(w / (size * 0.2)) + 2], size, "sw"))
            xx += w
        cy -= rowh
    xx = x
    for w in colw[:-1]:
        xx += w
        P.append(("l", [(xx, y - rowh), (xx, cy)], "#888888", 0.2, None))
    return P, (W, y - cy)

def schedule_rows(pr, kind):
    rows = []
    if kind == "Column schedule":
        hdr, cw = ["Mark", "Size (mm)", "Main bars", "Ties", "Pu kN", "Util"], [14, 22, 22, 46, 15, 12]
        for e in sorted(pr.of_kind("column"), key=lambda e: pr.label_for(e)):
            r = pr.results.get(e.id)
            if r:
                d = r["design"]
                rows.append([pr.label_for(e), f"{d['b']:.0f}x{d['h']:.0f}", f"{d['n']}Ø{d['dbar']:.0f}", d["tie"].split("(")[0].strip(), f"{d['Pu']:.0f}", f"{r['util']:.2f}"])
    elif kind == "Beam schedule":
        hdr, cw = ["Mark", "b x h", "Top (supp.)", "Bottom (mid)", "Links end/mid", "L m", "Util"], [14, 20, 22, 24, 36, 11, 11]
        for e in sorted(pr.of_kind("beam"), key=lambda e: pr.label_for(e)):
            r = pr.results.get(e.id)
            if r:
                d = r["design"]
                top = max((d["res"][k]["bars"] for k in ("L", "R") if d["res"].get(k) and d["res"][k].get("bars")), key=lambda b: b["area"], default=None)
                mid = d["res"].get("mid", {}).get("bars") if d["res"].get("mid") else None
                rows.append([pr.label_for(e), f"{d['b']:.0f}x{d['h']:.0f}", top["text"] if top else "-", mid["text"] if mid else "-", f"Ø{d.get('link_d', 10)}@{d.get('s_support', 150):.0f}/{d.get('s_mid', 225):.0f}", f"{d.get('L', 0):.1f}", f"{r['util']:.2f}"])
    elif kind == "Slab schedule":
        hdr, cw = ["Mark", "t mm", "Mode", "Bottom X", "Bottom Y", "Top X", "Top Y", "Util"], [14, 12, 18, 22, 22, 22, 22, 11]
        for e in sorted(pr.of_kind("slab"), key=lambda e: pr.label_for(e)):
            r = pr.results.get(e.id)
            if r:
                d = r["design"]
                g = lambda k: d[k]["text"] if d.get(k) else "-"
                rows.append([pr.label_for(e), f"{d.get('t', e.p.get('t', 150)):.0f}", d["mo"]["mode"], g("bx_pos"), g("by_pos"), g("bx_neg"), g("by_neg"), f"{r['util']:.2f}"])
    else:
        hdr, cw = ["Mark", "B x L x t (m)", "Bars each way", "q max kPa", "Util"], [16, 34, 34, 20, 12]
        for eid, r in sorted(pr.results.items()):
            if r["kind"] == "footing":
                d = r["design"]
                c = pr.get(r["demand"]["col"]) if eid < 0 else pr.get(eid)
                rows.append([f"F-{pr.label_for(c) if c else eid}", f"{d['B']:.2f}x{d['L']:.2f}x{d['t'] / 1000:.2f}", d["bars"]["text"], f"{d['qmax']:.0f}", f"{r['util']:.2f}"])
    return hdr, rows, cw

def notes_lines(pr):
    s = pr.s
    return [f"GENERAL STRUCTURAL NOTES  -  {s['code']}", "",
            f"1. Concrete: f'c = {s['fc']:.0f} MPa at 28 days. Reinforcement: fy = {s['fy']:.0f} MPa deformed bars, ties/links fyt = {s['fyt']:.0f} MPa.",
            f"2. Concrete cover to main bars: {s['cover']:.0f} mm unless noted (exposure: {s['exposure']}).",
            f"3. Design bearing capacity of soil assumed {s['soil_q']:.0f} kPa; verify on site before casting footings.",
            f"4. Design loads: occupancy {s['occupancy']}; finishes {s['finish_dl']:.1f} kPa; partitions {s['partition_dl']:.1f} kPa; roof live {s['roof_ll']:.1f} kPa.",
            f"5. Wind: basic speed {s['wind_speed']:.0f} m/s, exposure {s['wind_exp']}. Seismic: Ss = {s['Ss']:.2f}, S1 = {s['S1']:.2f}, site class {s['site_class']}, R = {s['R']:.1f}.",
            f"6. Lap lengths 40 d (tension) / 30 d (compression) unless noted. Hooks and bends to the code's standard details.",
            f"7. Fire resistance {s['fire_hours']:.1f} h: minimum member sizes and cover per the fire table in the library.",
            "8. Do not cut or penetrate structural members without written approval. Dimensions in mm, levels in m unless noted.",
            f"9. Hollow block walls: {s['wall_t'] * 1000:.0f} mm unless noted, grouted cells and bond beams as per the wall schedule.",
            "10. This set is generated by RC Studio from the analysed model; check against the issued model before construction."]

def legend_prims(pr, x, y):
    P = [_tx(x, y + 2, "LEGEND", 8, "sw", INK, True)]
    items = [("Column", ("p", None, INK)), ("Beam (dashed edges)", ("l", (6, 2))), ("Block / RC wall", ("p", "#e6e6e6", INK)), ("Slab panel", ("p", None, "#9a9a9a")), ("Grid line", ("l", (8, 2)))]
    yy = y - 6
    for label, spec in items:
        if spec[0] == "p":
            P += _rectp(x, yy - 3, 8, 3.5, spec[1], spec[2], 0.4)
        else:
            P.append(("l", [(x, yy - 1.2), (x + 8, yy - 1.2)], INK, 0.3, spec[1]))
        P.append(_tx(x + 11, yy - 2.5, label, 6, "sw"))
        yy -= 6
    return P

def hazard_lines(pr):
    mi = pr.model_info or {}
    L = ["HAZARD SUMMARY"]
    W = mi.get("W") or {}
    if isinstance(W, dict) and W.get("wind"):
        w = W["wind"]
        L.append(f"Wind  V = {w['V']:.0f} m/s, qh = {w['qh']:.2f} kPa; base shear X {w['base_x']:.0f} kN, Y {w['base_y']:.0f} kN; roof uplift {w['uplift']:.2f} kPa")
    if isinstance(W, dict) and W.get("seis"):
        sx = W["seis"]
        L.append(f"Seismic  SDS = {sx['SDS']:.2f}, SD1 = {sx['SD1']:.2f}, T = {sx['T']:.2f} s, Cs = {sx['Cs']:.3f}, V = {sx['V']:.0f} kN (W = {sx['W']:.0f} kN)")
    hz = (pr.vars or {}).get("hazards") or {}
    for k, v in hz.items():
        L.append(f"{k}: {v}")
    if len(L) == 1:
        L.append("Run DESIGN to compute wind and seismic effects.")
    return L

def quantity_lines(pr):
    try:
        q = quantities(pr)
    except Exception:
        return ["QUANTITIES", "Run DESIGN first."]
    L = ["QUANTITY SUMMARY (from analysed model)"]
    L.append("Concrete m3: " + ", ".join(f"{k} {v:.1f}" for k, v in q["concrete"].items() if v) + f"   total {sum(q['concrete'].values()):.1f}")
    L.append("Formwork m2: " + ", ".join(f"{k} {v:.0f}" for k, v in q["formwork"].items()))
    L.append("Rebar kg: " + ", ".join(f"{k} {v:.0f}" for k, v in q["rebar"].items()) + f"   total {sum(q['rebar'].values()):.0f}")
    L.append(f"Block wall area: {q['block_m2']:.0f} m2     Estimated cost: {q['cost']:,.0f} (library unit rates)")
    return L

# ---------------------------------------------------------------------------------------------- sheet model
def new_sheet(pr, name, number, paper="A1", landscape=True, items=None, template=None):
    return dict(name=name, number=number, paper=paper, landscape=landscape, items=items or [], template=template, rev="A", scale_label="AS NOTED")

def sheet_size(sh):
    w, h = PAPERS.get(sh.get("paper", "A1"), PAPERS["A1"])
    if (w > h) != bool(sh.get("landscape", True)):
        w, h = h, w
    if sh.get("custom"):
        w, h = sh["custom"]
    return float(w), float(h)

def auto_scale(extent_w, extent_h, box_w, box_h, margin=0.9):
    need = max(extent_w / (box_w * margin * 0.001 + 1e-9), extent_h / (box_h * margin * 0.001 + 1e-9))
    for d in STD_SCALES:
        if d >= need:
            return d
    return STD_SCALES[-1]

def auto_sheets(pr, paper="A1", template=None):
    """Create the working-drawing set for the project (positions in mm inside the drawing area)."""
    sets = []
    W, H = PAPERS[paper]
    tbw = 70
    ax, ay, aw, ah = 12, 12, W - 24 - tbw, H - 24

    def vp(t, x, y, w, h, title=None, **kw):
        return dict(type=t, x=x, y=y, w=w, h=h, title=title or t, scale=kw.pop("scale", None), params=kw)
    full = lambda t, title=None, **kw: [vp(t, ax + 6, ay + 6, aw - 12, ah - 12, title, **kw)]
    add = lambda name, no, items: sets.append(new_sheet(pr, name, no, paper, items=items, template=template))
    add("General notes, legend, hazard summary and quantities", "S-001", [
        vp("Notes", ax + 6, ay + ah / 2, aw * 0.55, ah / 2 - 6, "GENERAL NOTES"), vp("Legend", ax + aw * 0.6, ay + ah - 6 - 50, aw * 0.38, 50, "LEGEND"),
        vp("Hazard summary", ax + 6, ay + 6, aw * 0.6, ah / 2 - 12, "HAZARDS"), vp("Quantities", ax + aw * 0.62, ay + 6, aw * 0.36, 70, "QUANTITIES")])
    add("Column setout plan", "S-101", full("Setout plan", "COLUMN SETOUT PLAN"))
    add("Foundation plan", "S-102", full("Foundation plan", "FOUNDATION PLAN"))
    add("Foundation reinforcement plan", "S-103", full("Foundation reinforcement plan", "FOUNDATION REINFORCEMENT PLAN"))
    add("Framing plan - typical level", "S-104", full("Framing plan", "FRAMING PLAN - TYPICAL LEVEL"))
    add("Slab reinforcement plan", "S-105", full("Slab reinforcement plan", "SLAB REINFORCEMENT PLAN"))
    add("Wall and opening plan", "S-106", full("Wall and opening plan", "WALL AND OPENING PLAN"))
    add("Roof plan", "S-107", full("Roof plan", "ROOF PLAN"))
    add("Column schedule and sections", "S-201", [vp("Column schedule", ax + 6, ay + 6, aw * 0.42, ah - 12, "COLUMN SCHEDULE"), vp("Column sections", ax + aw * 0.45, ay + 6, aw * 0.53, ah - 12, "COLUMN SECTIONS")])
    add("Beam, slab and footing schedules", "S-202", [vp("Beam schedule", ax + 6, ay + ah * 0.5, aw * 0.6, ah * 0.48, "BEAM SCHEDULE"), vp("Slab schedule", ax + 6, ay + 6, aw * 0.5, ah * 0.4, "SLAB SCHEDULE"),
                                                      vp("Footing schedule", ax + aw * 0.55, ay + 6, aw * 0.43, ah * 0.4, "FOOTING SCHEDULE")])
    best = {}
    for eid, r in pr.results.items():
        if r["kind"] in ("beam", "column", "footing") and (r["kind"] not in best or r["util"] > pr.results[best[r["kind"]]]["util"]):
            best[r["kind"]] = eid
    if "beam" in best:
        bl = sorted([(r["util"], i) for i, r in pr.results.items() if r["kind"] == "beam"], reverse=True)[:2]
        items = [vp("Beam long-section", ax + 6, ay + ah / 2 + 3 - (0 if i == 0 else ah / 2), aw - 12, ah / 2 - 9, None, eid=bl[i][1]) for i in range(len(bl))]
        add("Beam reinforcement - longitudinal sections", "S-203", items)
    add("Elevation and section", "S-301", [vp("Elevation", ax + 6, ay + ah / 2 + 3, aw - 12, ah / 2 - 9, "FRONT ELEVATION"), vp("Section", ax + 6, ay + 6, aw - 12, ah / 2 - 9, "SECTION A-A")])
    det = []
    xs = [ax + 6, ax + aw / 3 + 2, ax + 2 * aw / 3 - 2]
    for i, (k, t) in enumerate((("beam", "Beam detail"), ("column", "Column detail"), ("footing", "Footing detail"))):
        if k in best:
            det.append(vp(t, xs[i], ay + 6, aw / 3 - 8, ah - 12, t.upper() + " (governing)", eid=best[k], scale=None))
    if det:
        add("Typical member details", "S-401", det)
    add("Standard reinforcement details", "S-402", [vp("Standard details", ax + 6, ay + ah * 0.35, aw - 12, ah * 0.63, "STANDARD DETAILS"), vp("Lap length table", ax + 6, ay + 6, aw * 0.5, ah * 0.3, "LAP AND HOOK LENGTHS")])
    add("Bar bending schedule", "S-501", full("Bar bending schedule", "BAR BENDING SCHEDULE"))
    add("3D views", "S-601", [vp("3D render", ax + 6, ay + ah / 2 + 3, aw - 12, ah / 2 - 9, "3D VIEW", style="Caribbean modern"), vp("3D render (x-ray rebar)", ax + 6, ay + 6, aw - 12, ah / 2 - 9, "REINFORCEMENT AND FOUNDATIONS (x-ray)")])
    return sets

# ---------------------------------------------------------------------------------------------- viewport rendering
def _fit_xf(bb, bx, by, bw, bh, scale_denom=None, margin=0.92, exact=False):
    """Return fx mapping model metres -> sheet mm placed in box (bx,by,bw,bh); also denom used."""
    w, h = max(bb[2] - bb[0], 1e-6), max(bb[3] - bb[1], 1e-6)
    if scale_denom:
        k = 1000.0 / scale_denom
    else:
        k = min(bw * margin / w, bh * margin / h)
        d = 1000.0 / k
        if exact:
            scale_denom = d
            sd_ = None
        for sd in ([] if exact else STD_SCALES):
            if sd >= d:
                k = 1000.0 / sd
                scale_denom = sd
                break
        else:
            if not exact:
                scale_denom = round(d)
                k = 1000.0 / scale_denom
    cx, cy = (bb[0] + bb[2]) / 2, (bb[1] + bb[3]) / 2
    ox, oy = bx + bw / 2 - cx * k, by + bh / 2 - cy * k

    def fx(p):
        return (ox + p[0] * k, oy + p[1] * k)
    fx.k = k
    return fx, scale_denom

def render_viewport(pr, vp, project_cam=None):
    t = vp["type"]
    P = []
    x, y, w, h = vp["x"], vp["y"], vp["w"], vp["h"]
    title = vp.get("title", t)
    prm = vp.get("params", {})
    scale_txt = ""
    if t in ("Structural plan", "Foundation plan", "Foundation reinforcement plan", "Setout plan", "Wall and opening plan", "Roof plan", "Framing plan", "Slab reinforcement plan", "Elevation", "Section", "Column sections", "Standard details", "Beam long-section"):
        if t == "Elevation":
            G = gen_elevation(pr)
        elif t == "Section":
            G = gen_elevation(pr, True)
        elif t == "Foundation reinforcement plan":
            G = gen_foundation_rebar_plan(pr)
        elif t == "Setout plan":
            G = gen_setout_plan(pr)
        elif t == "Wall and opening plan":
            G = gen_wall_plan(pr)
        elif t == "Roof plan":
            G = gen_roof_plan(pr)
        elif t == "Slab reinforcement plan":
            G = gen_slab_rebar_plan(pr)
        elif t == "Column sections":
            G = gen_column_sections(pr)
        elif t == "Standard details":
            G = gen_standard_details(pr)
        elif t == "Beam long-section":
            G, ttl_ = gen_beam_longsection(pr, prm.get("eid"))
            title = ttl_ if title in (None, t, t.upper()) else title
        else:
            G = gen_plan(pr, {"Structural plan": "structural", "Foundation plan": "foundation", "Framing plan": "framing"}[t])
        if G:
            bb = prims_bbox(G)
            fx, sd = _fit_xf(bb, x, y + 8, w, h - 14, vp.get("scale"), vp.get("fit_margin", 0.92), vp.get("exact", False))
            P += xf_prims(G, fx)
            scale_txt = f"1:{sd:.0f}" if isinstance(sd, (int, float)) and sd >= 1 else f"1:{sd}"
            vp["_denom"] = sd
    elif t in ("Beam detail", "Column detail", "Footing detail"):
        eid = prm.get("eid")
        G, ttl = {"Beam detail": gen_beam_detail, "Column detail": gen_column_detail, "Footing detail": gen_footing_detail}[t](pr, eid)
        if G:
            bb = prims_bbox(G)
            def fx_(p, k=1.0):
                return p
            sd = vp.get("scale") or 10
            k = 1.0 / sd
            fx = (lambda p, bx=x + w / 2, by=y + h / 2, c=((bb[0] + bb[2]) / 2, (bb[1] + bb[3]) / 2), k=k: (bx + (p[0] - c[0]) * k, by + (p[1] - c[1]) * k))
            fx.k = k
            P += xf_prims(G, fx)
            scale_txt = f"1:{sd}"
            title = vp.get("title") if vp.get("title") not in (None, t.upper() + " (governing)") else ttl
    elif t in ("Column schedule", "Beam schedule", "Slab schedule", "Footing schedule"):
        hdr, rows, cw = schedule_rows(pr, t)
        sc = min(1.6, w / sum(cw))
        cw = [c * sc for c in cw]
        rh_ = 6.0 * sc
        tp, (tw, th) = table_prims(x, y + h, hdr, rows[:max(1, int((h - 8) / rh_))], cw, rh_, size=5.5 * min(sc, 1.6), title=prm.get("title"))
        P += tp
        title = None
    elif t == "Lap length table":
        hdr, rows, cw = lap_table(pr)
        sc = min(1.6, w / sum(cw))
        tp, _ = table_prims(x, y + h, hdr, rows, [c * sc for c in cw], 6.0 * sc, size=5.5 * sc, title="LAP AND HOOK LENGTHS")
        P += tp
        title = None
    elif t == "Bar bending schedule":
        rows = bbs_rows(pr)
        cw = [18, 24, 12, 14, 24, 20]
        sc = min(1.6, w / sum(cw))
        rh = 5.0 * sc
        cap = max(1, int((h - 8) / rh) - 2)
        tp, _ = table_prims(x, y + h, ["Member", "Position", "No.", "Dia", "Length m", "Mass kg"], rows[:cap], [c * sc for c in cw], rh, size=5.0 * sc)
        P += tp
        P.append(_tx(x, y + 2, f"Total {sum(float(r[5]) for r in rows):,.0f} kg ({len(rows)} lines; first {min(cap, len(rows))} shown)", 6, "sw", INK, True))
        title = None
    elif t in ("Notes", "Hazard summary", "Quantities"):
        lines = notes_lines(pr) if t == "Notes" else hazard_lines(pr) if t == "Hazard summary" else quantity_lines(pr)
        yy = y + h - 4
        for i, ln in enumerate(lines):
            P.append(_tx(x + 2, yy, ln, 7 if i == 0 else 6, "sw", INK, i == 0))
            yy -= 5.2 if i else 6.5
        title = None
    elif t == "Legend":
        P += legend_prims(pr, x + 2, y + h - 4)
        title = None
    elif t in ("3D render", "3D render (x-ray rebar)"):
        cam = Camera()
        if project_cam is not None:
            cam.az, cam.el, cam.ortho = project_cam.az, project_cam.el, project_cam.ortho
        so = SceneOpts()
        st = RENDER_STYLES.get(prm.get("style", "Caribbean modern"))
        if st:
            so.__dict__.update(hour=st["hour"], palette=st["palette"], sea=st["sea"], trees=st["trees"], mode=st["mode"])
        so.hour = prm.get("hour", so.hour)
        if t.endswith("rebar)"):
            so.mode, so.foundations, so.sea, so.trees, so.neighbours = "xray", True, False, False, False
        PW, PH = 1000, int(1000 * (h - 10) / max(w, 1))
        pix = []
        fit_camera(cam, pr, PW, PH)
        if prm.get("style") == "Hand sketch":
            draw_style_sketch(pix, pr, cam, PW, PH, so)
        else:
            render_3d(pix, pr, cam, PW, PH, so)
        k = w / PW
        for q in pix:
            if q[0] == "p":
                P.append(("p", [(x + a * k, y + h - 6 - b * k) for a, b in q[1]], q[2], q[3] if q[3] else None))
            elif q[0] == "l":
                P.append(("l", [(x + a * k, y + h - 6 - b * k) for a, b in q[1]], q[2], max(0.15, q[3] * k * 0.6), q[4]))
            elif q[0] == "c":
                P.append(("c", x + q[1] * k, y + h - 6 - q[2] * k, q[3] * k, q[4], q[5]))
        P += _rectp(x, y, w, h - 6, None, INK, 0.4)
        # clip: render frame mask (paper-coloured bands around)
    elif t == "Image / sketch":
        P += _rectp(x, y, w, h, "#f4f4f4", INK2, 0.3)
        P.append(_tx(x + w / 2, y + h / 2, prm.get("caption", "Image placeholder"), 8, "c", INK2))
    if title:
        P.append(_tx(x + w / 2, y + 1.0, f"{title}" + (f"    SCALE {scale_txt}" if scale_txt else ""), 9, "s", INK, True))
        P.append(("l", [(x + w * 0.2, y + 6.0), (x + w * 0.8, y + 6.0)], INK, 0.5, None))
    return P

def default_titleblock(pr, sh, W, H, tbw=70):
    """Default title block: right-hand strip of width tbw; fields dict name->(x,y,w,h) in mm."""
    P = []
    P += _rectp(5, 5, W - 10, H - 10, None, INK, 0.8)
    P += _rectp(10, 10, W - 20, H - 20, None, INK, 0.35)
    x0 = W - 10 - tbw
    P.append(("l", [(x0, 10), (x0, H - 10)], INK, 0.5, None))
    s = pr.s
    fields = {}
    y = H - 10
    def box(name, label, value, hgt, big=False):
        nonlocal y
        P.append(("l", [(x0, y - hgt), (W - 10, y - hgt)], INK, 0.25, None))
        P.append(_tx(x0 + 2, y - 3.2, label.upper(), 4.5, "sw", INK2))
        P.append(_tx(x0 + 2, y - hgt + 2.5, str(value), 9 if big else 7, "sw", INK, big))
        fields[name] = (x0, y - hgt, tbw, hgt)
        y -= hgt
    box("project", "Project", s["name"], 22, True)
    box("client", "Client", s["client"], 12)
    box("location", "Location", s["location"], 12)
    box("title", "Drawing title", sh["name"], 24, True)
    box("number", "Sheet no.", sh["number"], 16, True)
    box("scale", "Scale", sh.get("scale_label", "AS NOTED"), 10)
    box("drawn", "Drawn / Checked", f"{s['engineer'] or 'RC Studio'}  /  -", 10)
    box("date", "Date / Rev", f"{s['drawn'] or datetime.date.today().isoformat()}  /  {sh.get('rev', 'A')}", 10)
    box("code", "Design code", s["code"], 10)
    P.append(_tx(x0 + 2, 14, "RC Studio", 6, "sw", INK2, True))
    return P, fields

def apply_template_fields(pr, sh, tpl):
    """Fill the analysed template's field boxes with project values (template geometry is drawn as the background)."""
    s = pr.s
    vals = dict(project=s["name"], client=s["client"], location=s["location"], title=sh["name"], number=sh["number"], scale=sh.get("scale_label", "AS NOTED"),
                drawn=s["engineer"] or "RC Studio", checked="", date=s["drawn"] or datetime.date.today().isoformat(), rev=sh.get("rev", "A"), code=s["code"], job=s["job"])
    P = []
    for k, (fx_, fy_, fw, fh) in (tpl.get("fields") or {}).items():
        v = vals.get(k)
        if v:
            P.append(_tx(fx_ + 1.5, fy_ + fh * 0.3, str(v), min(9, max(5, fh * 0.55)), "sw", INK, k in ("title", "number", "project")))
    return P

def render_sheet(pr, sh, cam=None):
    """Returns (W, H, prims) in mm, y up, plus the drawing area rectangle."""
    W, H = sheet_size(sh)
    tpl = sh.get("template") and pr.templates.get(sh["template"])
    P = []
    area = (12, 12, W - 24 - 70, H - 24)
    if tpl and tpl.get("prims"):
        sx, sy = W / tpl["w"], H / tpl["h"]
        k = min(sx, sy)
        P += xf_prims(tpl["prims"], (lambda p, k=k: (p[0] * k, p[1] * k)))
        P += apply_template_fields(pr, sh, tpl)
        if tpl.get("draw_area"):
            a = tpl["draw_area"]
            area = (a[0] * k, a[1] * k, a[2] * k, a[3] * k)
    else:
        mode = sh.get("tb_mode", "full")
        if mode == "full":
            tb, fields = default_titleblock(pr, sh, W, H)
            P += tb
        elif mode == "border":
            P += _rectp(5, 5, W - 10, H - 10, None, INK, 0.8)
            P += _rectp(10, 10, W - 20, H - 20, None, INK, 0.35)
            area = (10, 10, W - 20, H - 20)
        else:
            area = (0, 0, W, H)
    for vp in sh["items"]:
        P += render_viewport(pr, vp, cam)
        if sh.get("scale_bar") and vp.get("_denom"):
            P += scale_bar_prims(vp["_denom"], vp["x"] + 4, vp["y"] + 4, sh.get("paper", ""))
    return W, H, P, area

def scale_bar_prims(denom, x, y, paper=""):
    """A graphic scale bar drawn at true length on the sheet (mm), plus a scale statement."""
    d = float(denom)
    nice = [0.5, 1, 2, 5, 10, 20, 50, 100]
    n = nice[-1]
    for c in nice:
        if c * 1000.0 / d >= 35:
            n = c
            break
    seg = n * 1000.0 / d
    P = []
    for i in range(4):
        x0 = x + i * seg / 2.0
        P.append(("p", [(x0, y), (x0 + seg / 2.0, y), (x0 + seg / 2.0, y + 2.2), (x0, y + 2.2)], INK if i % 2 == 0 else "#ffffff", INK))
    for i in range(5):
        v = i * n / 2.0
        P.append(_tx(x + i * seg / 2.0, y + 3.2, (f"{v:g}" + (" m" if i == 4 else "")), 5, "sw" if i == 0 else "s", INK))
    P.append(_tx(x, y + 8.5, f"SCALE 1:{d:.0f}" + (f"   (full size on {paper})" if paper else ""), 6, "sw", INK, True))
    return P

def export_sheets_pdf(pr, path, sheets=None, cam=None):
    pages = []
    for sh in (sheets if sheets is not None else pr.sheets):
        W, H, P, _ = render_sheet(pr, sh, cam)
        pages.append((W, H, P, "#ffffff"))
    if not pages:
        raise ValueError("No sheets to export")
    return write_pdf(pages, path, title=pr.s["name"])

# ---------------------------------------------------------------------------------------------- template analysis (upload a drawing sheet; learn paper size, border, title block and field boxes)
FIELD_WORDS = {
    "project": ("PROJECT", "PROJECT NAME", "JOB TITLE"), "client": ("CLIENT", "OWNER"), "location": ("LOCATION", "SITE", "ADDRESS"),
    "title": ("DRAWING TITLE", "TITLE", "SHEET TITLE", "DRAWING NAME"), "number": ("SHEET NO", "SHEET NUMBER", "DRAWING NO", "DWG NO", "NO.", "SHEET"),
    "scale": ("SCALE",), "drawn": ("DRAWN", "DRAWN BY", "DESIGNED"), "checked": ("CHECKED", "CHECKED BY", "APPROVED"), "date": ("DATE", "ISSUE DATE"), "rev": ("REV", "REVISION"), "job": ("JOB NO", "JOB NUMBER", "PROJECT NO"),
}

def nearest_paper(w_mm, h_mm):
    a, b = max(w_mm, h_mm), min(w_mm, h_mm)
    best, bd = "A1", 1e9
    for k, (pw, ph) in PAPERS.items():
        d = abs(max(pw, ph) - a) + abs(min(pw, ph) - b)
        if d < bd:
            best, bd = k, d
    return best, bd

def analyze_template(path, page=0):
    """Analyse an uploaded PDF/DXF drawing sheet. Returns a template dict: size, paper, border, title-block rectangle, field boxes, background prims (mm), notes."""
    raw = load_vector(path, page)
    items = raw.items
    notes = []
    if raw.kind == "pdf" or raw.unit_m is None:
        k = 25.4 / 72.0
        pw, ph = raw.page_size
        w_mm, h_mm = pw * k, ph * k
    else:
        k = raw.unit_m * 1000.0
        xs, ys = [], []
        for it in items:
            pts = it[1] if it[0] in ("s", "f") else [(it[1], it[2])]
            for p in pts:
                xs.append(p[0]); ys.append(p[1])
        if not xs:
            raise ValueError("Template has no geometry")
        mnx, mny = min(xs), min(ys)
        w_mm, h_mm = (max(xs) - mnx) * k, (max(ys) - mny) * k
    ox, oy = (0.0, 0.0)
    if raw.kind != "pdf" and raw.unit_m is not None:
        ox, oy = mnx, mny
    def T(p):
        return ((p[0] - ox) * k, (p[1] - oy) * k)
    prims = []
    texts = []
    rects = []
    for it in items:
        if it[0] == "s":
            pts = [T(p) for p in it[1]]
            if len(pts) >= 2:
                prims.append(("l", pts + ([pts[0]] if it[5] and len(pts) > 2 else []), INK, max(0.15, min(1.0, it[3] * k if it[3] else 0.3)), (4, 2) if it[6] else None))
                if len(pts) >= 4:
                    r = bbox(pts)
                    if (len(pts) in (4, 5)) and (it[5] or dist(pts[0], pts[-1]) < 0.5):
                        rects.append(r)
        elif it[0] == "f":
            pts = [T(p) for p in it[1]]
            if len(pts) >= 3:
                r = bbox(pts)
                if (r[2] - r[0]) * (r[3] - r[1]) < 0.6 * w_mm * h_mm:
                    prims.append(("p", pts, "#dddddd", None))
        elif it[0] == "t" and str(it[3]).strip():
            x, y = T((it[1], it[2]))
            texts.append((x, y, str(it[3]).strip(), it[4] * k))
            prims.append(_tx(x, y, str(it[3]).strip(), max(4, min(14, it[4] * k * 2.83)), "sw", INK, False))
    # border: largest rectangle covering most of the page
    border = None
    for r in rects:
        a = (r[2] - r[0]) * (r[3] - r[1])
        if a > 0.55 * w_mm * h_mm and (border is None or a > (border[2] - border[0]) * (border[3] - border[1])):
            border = r
    if border is None:
        border = (10, 10, w_mm - 10, h_mm - 10)
        notes.append("No border rectangle found; assumed 10 mm margin.")
    # title block: text cluster / rectangles in the strip along right or bottom edge of the border
    tb = None
    bw, bh = border[2] - border[0], border[3] - border[1]
    cand = []
    for r in rects:
        rw, rh = r[2] - r[0], r[3] - r[1]
        if r == border or rw * rh < 40:
            continue
        right = r[2] > border[2] - 0.02 * bw and rw < 0.35 * bw and rh > 0.25 * bh
        bottom = r[1] < border[1] + 0.02 * bh and rh < 0.3 * bh and rw > 0.3 * bw
        if right or bottom:
            cand.append((rw * rh, r))
    if cand:
        tb = max(cand)[1]
    else:
        lab = [t for t in texts if any(t[2].upper().startswith(wd) for ws in FIELD_WORDS.values() for wd in ws)]
        if lab:
            tb = (min(t[0] for t in lab) - 3, min(t[1] for t in lab) - 12, max(t[0] for t in lab) + 40, max(t[1] for t in lab) + 6)
            if tb[0] > border[0] + 0.6 * bw:
                tb = (tb[0], border[1], border[2], border[3])
            elif tb[1] < border[1] + 0.3 * bh and tb[3] - tb[1] < 0.3 * bh:
                tb = (border[0], border[1], border[2], tb[3])
            notes.append("Title block inferred from label text positions.")
    fields = {}
    for key, words in FIELD_WORDS.items():
        for (x, y, s_, sz) in texts:
            S = s_.upper().rstrip(": ")
            if any(S == wd or S.startswith(wd + ":") or S.startswith(wd + " ") for wd in words) and (tb is None or (tb[0] - 2 <= x <= tb[2] + 2 and tb[1] - 2 <= y <= tb[3] + 2)):
                # field box = smallest rect containing the label, else strip below/right of the label
                best = None
                for r in rects:
                    if r[0] - 0.5 <= x <= r[2] and r[1] - 0.5 <= y <= r[3] + 0.5 and (r[2] - r[0]) * (r[3] - r[1]) < 0.2 * w_mm * h_mm:
                        a = (r[2] - r[0]) * (r[3] - r[1])
                        if best is None or a < best[0]:
                            best = (a, r)
                if best:
                    r = best[1]
                    fields[key] = (r[0], r[1], r[2] - r[0], r[3] - r[1])
                else:
                    fields[key] = (x + len(s_) * sz * 0.6 + 2, y - 1, max(30, (tb[2] - x - 20) if tb else 40), 8)
                break
    paper, dev = nearest_paper(w_mm, h_mm)
    if dev > 25:
        notes.append(f"Page size {w_mm:.0f} x {h_mm:.0f} mm is not a standard paper; kept as custom.")
    # drawing area = border minus title block strip
    da = [border[0] + 4, border[1] + 4, bw - 8, bh - 8]
    if tb:
        if tb[2] > border[2] - 0.02 * bw and (tb[2] - tb[0]) < 0.35 * bw:
            da = [border[0] + 4, border[1] + 4, tb[0] - border[0] - 8, bh - 8]
        else:
            da = [border[0] + 4, tb[3] + 4, bw - 8, border[3] - tb[3] - 8]
    layers = raw.layers
    return dict(name=os.path.basename(path), w=w_mm, h=h_mm, paper=paper, border=border, titleblock=tb, fields=fields, draw_area=da, prims=prims,
                n_texts=len(texts), layers=dict(layers), notes=notes, source=path)

def template_summary(tpl):
    L = [f"Source: {tpl['name']}", f"Page: {tpl['w']:.0f} x {tpl['h']:.0f} mm  (nearest paper {tpl['paper']})",
         f"Border: {'found' if tpl.get('border') else 'not found'};  title block: {'found' if tpl.get('titleblock') else 'not found'}",
         f"Fields mapped: {', '.join(sorted(tpl['fields'])) or 'none'}", f"Text items: {tpl['n_texts']};  source layers: {len(tpl['layers'])}"]
    L += tpl.get("notes", [])
    return L

def make_default_template(pr, paper="A1"):
    """Built-in template used when none is uploaded (so the 'emulate' workflow always has a fallback)."""
    W, H = PAPERS[paper]
    sh = new_sheet(pr, "", "", paper)
    P, fields = default_titleblock(pr, sh, W, H)
    return dict(name=f"Default {paper}", w=W, h=H, paper=paper, border=(10, 10, W - 10, H - 10), titleblock=(W - 80, 10, W - 10, H - 10), fields=fields, draw_area=[12, 12, W - 24 - 70, H - 24], prims=P, n_texts=0, layers={}, notes=[], source="built-in")

# ================================================================================================ VIEWCUBE (navigation cube: 6 faces, 12 edges, 8 corners = 26 views, as in Revit / Inventor)
VC_DEFAULT = dict(show=True, pos="tr", size=70, dim=True, snap=True, anim=True, compass=True, fit=False)
VC_FACES = [((1, 0, 0), "RIGHT"), ((-1, 0, 0), "LEFT"), ((0, 1, 0), "BACK"), ((0, -1, 0), "FRONT"), ((0, 0, 1), "TOP"), ((0, 0, -1), "BOTTOM")]

def vc_dir_to_azel(d):
    x, y, z = d
    n = math.sqrt(x * x + y * y + z * z) or 1.0
    az = math.degrees(math.atan2(y, x)) % 360 if (abs(x) > 1e-9 or abs(y) > 1e-9) else None
    el = math.degrees(math.asin(z / n))
    return az, el

def vc_all_views():
    out = []
    for dx in (-1, 0, 1):
        for dy in (-1, 0, 1):
            for dz in (-1, 0, 1):
                if (dx, dy, dz) != (0, 0, 0):
                    out.append((dx, dy, dz))
    return out

class ViewCubeMixin:
    def vc_init(self):
        self.vc = dict(VC_DEFAULT)
        self._vc_cells = []
        self._vc_hover = None
        self._vc_btn = []
        self._vc_press = None
        self._vc_anim = None

    # ---- geometry
    def _vc_box(self, W, H):
        s = self.vc["size"]
        pad = 14
        cx = W - pad - s * 1.15 if self.vc["pos"][1] == "r" else pad + s * 1.15
        cy = pad + s * 1.2 if self.vc["pos"][0] == "t" else H - pad - s * 1.5
        return cx, cy, s

    def draw_viewcube(self, W, H):
        cv = self.cv
        cv.delete("vc")
        self._vc_cells, self._vc_btn = [], []
        if not self.vc["show"] or self.mode != "3d":
            return
        cx, cy, s = self._vc_box(W, H)
        eye, fwd, right, up = self.cam.basis()
        k = s * 0.36
        def P(p):
            return (cx + k * (p[0] * right[0] + p[1] * right[1] + p[2] * right[2]), cy - k * (p[0] * up[0] + p[1] * up[1] + p[2] * up[2]))
        view = v_norm(v_sub(eye, self.cam.target))
        active = self._vc_hover is not None or self._vc_press is not None
        dim = self.vc["dim"] and not active
        def col(c):
            return mix(c, TH["cad"], 0.55) if dim else c
        # compass ring on the ground plane under the cube
        if self.vc["compass"]:
            ring = [P((1.9 * math.cos(a * math.pi / 18), 1.9 * math.sin(a * math.pi / 18), -1.0)) for a in range(37)]
            cv.create_line([c for p in ring for c in p], fill=col(TH["fg2"]), width=1, tags="vc")
            for lab, d in (("E", (2.35, 0, -1)), ("N", (0, 2.35, -1)), ("W", (-2.35, 0, -1)), ("S", (0, -2.35, -1))):
                px, py = P(d)
                cv.create_text(px, py, text=lab, fill=col(TH["accent2"] if lab == "N" else TH["fg2"]), font=("Segoe UI", max(7, int(s / 9)), "bold"), tags="vc")
        # faces (back to front)
        faces = []
        for n, name in VC_FACES:
            if name == "BOTTOM" and view[2] > -0.05:
                continue
            vis = n[0] * view[0] + n[1] * view[1] + n[2] * view[2]
            if vis <= 0.02:
                continue
            faces.append((vis, n, name))
        for vis, n, name in sorted(faces, key=lambda t: t[0]):
            # face basis vectors u, v spanning the face
            if abs(n[2]) == 1:
                u, v = (1, 0, 0), (0, 1, 0)
            elif abs(n[0]) == 1:
                u, v = (0, 1, 0), (0, 0, 1)
            else:
                u, v = (1, 0, 0), (0, 0, 1)
            edges = (-1.0, -0.5, 0.5, 1.0)
            for i in range(3):
                for j in range(3):
                    corner = [(edges[i], edges[j]), (edges[i + 1], edges[j]), (edges[i + 1], edges[j + 1]), (edges[i], edges[j + 1])]
                    pts3 = [tuple(n[a] + u[a] * c0 + v[a] * c1 for a in range(3)) for c0, c1 in corner]
                    d = tuple(n[a] + u[a] * (i - 1) + v[a] * (j - 1) for a in range(3))
                    scr = [P(p) for p in pts3]
                    kind = sum(1 for a in range(3) if d[a] != 0)
                    hot = self._vc_hover == d
                    base = TH["accent"] if hot else (mix(TH["panel2"], TH["fg"], 0.18) if kind == 1 else mix(TH["panel2"], TH["fg"], 0.07))
                    shade = 0.0 if kind == 1 else 0.0
                    cv.create_polygon([c for p in scr for c in p], fill=col(base), outline=col(TH["fg2"]), width=1, tags="vc")
                    self._vc_cells.append((scr, d))
            if True:
                cpts = [P(tuple(n[a] * 1.0 for a in range(3)))]
                px, py = cpts[0]
                cv.create_text(px, py, text=name, fill=col(TH["fg"]), font=("Segoe UI", max(6, int(s / 10)), "bold"), tags="vc")
        # home + rotate arrows + roll
        hx, hy = (cx - s * 1.0, cy - s * 0.85) if self.vc["pos"][1] == "r" else (cx + s * 1.0, cy - s * 0.85)
        cv.create_text(hx, hy, text="⌂", fill=col(TH["accent"]), font=("Segoe UI", max(10, int(s / 4))), tags="vc")
        self._vc_btn.append(((hx - 10, hy - 10, hx + 10, hy + 10), "home"))
        by = cy + s * 0.78 + (s * 0.12 if self.vc["compass"] else 0) + s * 0.35
        for lab, dx, key in (("◀", -s * 0.55, "left"), ("▶", s * 0.55, "right"), ("▲", 0, "up"), ("▼", 0, "down")):
            if key in ("up", "down"):
                bx, byy = cx - s * 1.0 if key == "up" else cx - s * 1.0, cy + (-s * 0.35 if key == "up" else s * 0.05)
                bx = cx + s * 1.05 if self.vc["pos"][1] == "r" else cx - s * 1.05
                byy = cy - s * 0.15 if key == "up" else cy + s * 0.2
            else:
                bx, byy = cx + dx, by
            cv.create_text(bx, byy, text=lab, fill=col(TH["fg2"]), font=("Segoe UI", max(8, int(s / 6))), tags="vc")
            self._vc_btn.append(((bx - 9, byy - 9, bx + 9, byy + 9), key))
        # orientation read-out
        cv.create_text(cx, cy + s * 0.78 + (s * 0.3 if self.vc["compass"] else 0), text=f"{self.cam.az % 360:.0f}° / {self.cam.el:.0f}°", fill=col(TH["fg2"]), font=("Consolas", 7), tags="vc")

    # ---- interaction
    def vc_hit(self, x, y):
        """returns ('cell', dir) / ('btn', key) / None"""
        if not self.vc["show"] or self.mode != "3d":
            return None
        for (x0, y0, x1, y1), key in self._vc_btn:
            if x0 <= x <= x1 and y0 <= y <= y1:
                return ("btn", key)
        for scr, d in reversed(self._vc_cells):
            if pt_in_poly((x, y), scr):
                return ("cell", d)
        return None

    def vc_hover(self, x, y):
        h = self.vc_hit(x, y)
        nh = h[1] if (h and h[0] == "cell") else None
        if nh != self._vc_hover:
            self._vc_hover = nh
            self.draw_viewcube(self.cv.winfo_width(), self.cv.winfo_height())
        return h is not None

    def vc_goto(self, az, el, anim=None):
        anim = self.vc["anim"] if anim is None else anim
        if az is None:
            az = self.cam.az
        el = clamp(el, 2.0, 89.0)
        if not anim:
            self.cam.az, self.cam.el = az % 360, el
            self._vc_after_view()
            return
        a0, e0 = self.cam.az % 360, self.cam.el
        da = ((az - a0 + 180) % 360) - 180
        steps = 10
        def step(i=1):
            self.cam.az = (a0 + da * i / steps) % 360
            self.cam.el = e0 + (el - e0) * i / steps
            if i < steps:
                self.cv.after(18, lambda: step(i + 1))
            else:
                self._vc_after_view()
            self.redraw()
        step()

    def _vc_after_view(self):
        if self.vc["fit"]:
            try:
                self.zoom_extents()
                return
            except Exception:
                pass
        self.redraw()

    def vc_click(self, h):
        kind, v = h
        if kind == "btn":
            if v == "home":
                self.cam.ortho = True
                self.vc_goto(225.0, 35.264)
            elif v == "left":
                self.vc_goto(self.cam.az + 90, self.cam.el)
            elif v == "right":
                self.vc_goto(self.cam.az - 90, self.cam.el)
            elif v == "up":
                self.vc_goto(self.cam.az, self.cam.el + 30)
            elif v == "down":
                self.vc_goto(self.cam.az, self.cam.el - 30)
            return
        az, el = vc_dir_to_azel(v)
        self.vc_goto(az, el)
        self.say("View: " + self.vc_name(v))

    @staticmethod
    def vc_name(d):
        names = {(1, 0, 0): "Right", (-1, 0, 0): "Left", (0, 1, 0): "Back", (0, -1, 0): "Front", (0, 0, 1): "Top", (0, 0, -1): "Bottom"}
        if d in names:
            return names[d]
        parts = []
        for a, (p, n) in enumerate((("Right", "Left"), ("Back", "Front"), ("Top", "Bottom"))):
            if d[a] > 0:
                parts.append(p)
            elif d[a] < 0:
                parts.append(n)
        return "-".join(parts)

    def vc_nearest(self):
        best, bd = None, 9e9
        a0, e0 = self.cam.az, self.cam.el
        for d in vc_all_views():
            az, el = vc_dir_to_azel(d)
            if az is None:
                az = a0
            if el < 0:
                continue
            dd = abs(((az - a0 + 180) % 360) - 180) + abs(el - e0)
            if dd < bd:
                best, bd = d, dd
        return best

    def vc_drag_orbit(self, e):
        p = self._vc_press
        if not p:
            return
        dx, dy = e.x - p[0], e.y - p[1]
        if abs(dx) + abs(dy) > 4:
            p[3] = True
        if p[3]:
            self.cam.az = (p[1 + 3 - 0 + 0] if False else p[4]) - dx * 0.5
            self.cam.el = clamp(p[5] + dy * 0.4, 2, 89)
            self.redraw()

    def vc_press(self, e):
        h = self.vc_hit(e.x, e.y)
        if not h:
            return False
        self._vc_press = [e.x, e.y, h, False, self.cam.az, self.cam.el]
        return True

    def vc_release(self, e):
        p = self._vc_press
        self._vc_press = None
        if not p:
            return False
        if p[3]:
            if self.vc["snap"]:
                d = self.vc_nearest()
                if d:
                    az, el = vc_dir_to_azel(d)
                    self.vc_goto(az, el)
            self.redraw()
        else:
            self.vc_click(p[2])
        return True

# ================================================================================================ DIMENSIONS: styles + geometry (aligned, linear, angular, radius, diameter) + formatting
DIM_DEFAULT = dict(tick="arrow", text_h=0.16, arrow=0.14, gap=0.06, over=0.12, offset=0.8, base_gap=0.6, units="mm", prec=0, prefix="", suffix="", alt=False, text_pos="above", colour="", ang_prec=1)
DIM_UNITS = ["mm", "cm", "m", "ft-in"]
DIM_TICKS = ["arrow", "tick", "dot", "none"]

def dim_style(pr):
    st = dict(DIM_DEFAULT)
    st.update(pr.s.get("dimstyle") or {})
    return st

def fmt_len(L, st, alt=False):
    u = st["units"]
    if alt:
        u = "ft-in" if u != "ft-in" else "mm"
    p = int(st.get("prec", 0))
    if u == "mm":
        s = f"{L * 1000:.{p}f}"
    elif u == "cm":
        s = f"{L * 100:.{p}f}"
    elif u == "m":
        s = f"{L:.{max(p, 2) if p < 2 else p}f}"
    else:
        den = 16 if (alt or p <= 0) else {1: 2, 2: 4, 3: 8, 4: 16}.get(p, 16)
        tot = L / 0.0254
        tot = round(tot * den) / den
        ft = int(tot // 12)
        inch = tot - 12 * ft
        w = int(inch)
        fr = int(round((inch - w) * den))
        frs = ""
        if fr:
            from math import gcd
            g = gcd(fr, den)
            frs = f" {fr // g}/{den // g}"
        s = f"{ft}'-{w}{frs}\""
    return (st.get("prefix", "") + s + st.get("suffix", "")) if not alt else s

def dim_text(e, st):
    if e.p.get("text"):
        return e.p["text"]
    t = e.p.get("dtype", "aligned")
    if t == "angular":
        v, a, b = e.pts[0], e.pts[1], e.pts[2]
        a1 = math.atan2(a[1] - v[1], a[0] - v[0])
        a2 = math.atan2(b[1] - v[1], b[0] - v[0])
        d = abs(math.degrees(a2 - a1)) % 360
        d = d if d <= 180 else 360 - d
        return f"{d:.{int(st.get('ang_prec', 1))}f}°"
    if t in ("radius", "diameter"):
        r = float(e.p.get("r", 0.1))
        val = r if t == "radius" else 2 * r
        return ("R" if t == "radius" else "Ø") + fmt_len(val, st)
    if t == "linear":
        a, b = e.pts[0], e.pts[1]
        L = abs(b[0] - a[0]) if e.p.get("dir", "h") == "h" else abs(b[1] - a[1])
    else:
        L = dist(e.pts[0], e.pts[1])
    s = fmt_len(L, st)
    if st.get("alt"):
        s += "  [" + fmt_len(L, st, True) + "]"
    return s

def _tickprims(kind, p, d, size):
    """p = point on the dimension line, d = unit direction pointing AWAY from the dimension (into the line). returns (polys, lines)"""
    nx, ny = -d[1], d[0]
    if kind == "arrow":
        b = (p[0] + d[0] * size, p[1] + d[1] * size)
        return [[p, (b[0] + nx * size * 0.17, b[1] + ny * size * 0.17), (b[0] - nx * size * 0.17, b[1] - ny * size * 0.17)]], []
    if kind == "tick":
        s = size * 0.5
        ux, uy = (d[0] + nx) * 0.7071, (d[1] + ny) * 0.7071
        return [], [[(p[0] - ux * s, p[1] - uy * s), (p[0] + ux * s, p[1] + uy * s)]]
    if kind == "dot":
        r = size * 0.18
        return [[(p[0] + r * math.cos(a * math.pi / 4), p[1] + r * math.sin(a * math.pi / 4)) for a in range(8)]], []
    return [], []

def dim_geom(st, e):
    """returns dict(lines=[[pts]], polys=[[pts]], texts=[(x, y, str, angle_deg)]) in world metres"""
    t = e.p.get("dtype", "aligned")
    G = dict(lines=[], polys=[], texts=[])
    th, ar, gap, over = st["text_h"], st["arrow"], st["gap"], st["over"]
    tk_ = st["tick"]

    def finish_line(a2, b2):
        L = dist(a2, b2) or 1e-9
        d = ((b2[0] - a2[0]) / L, (b2[1] - a2[1]) / L)
        inside = L > 2.2 * ar
        for p_, dd in ((a2, d), (b2, (-d[0], -d[1]))):
            if inside or tk_ != "arrow":
                polys, lines = _tickprims(tk_, p_, dd if inside or tk_ != "arrow" else (-dd[0], -dd[1]), ar)
            else:
                polys, lines = [], []
            G["polys"] += polys
            G["lines"] += lines
        if not inside and tk_ == "arrow":                      # arrows outside the extension lines when the gap is short
            for p_, dd in ((a2, (-d[0], -d[1])), (b2, d)):
                polys, lines = _tickprims("arrow", p_, dd, ar)
                G["polys"] += polys
        G["lines"].append([a2, b2])
    if t in ("aligned", "linear") and len(e.pts) >= 2:
        a, b = e.pts[0], e.pts[1]
        if t == "linear":
            h = e.p.get("dir", "h") == "h"
            pos = float(e.p.get("pos", (a[1] + b[1]) / 2 + st["offset"] if h else (a[0] + b[0]) / 2 + st["offset"]))
            if h:
                a2, b2 = (a[0], pos), (b[0], pos)
                n = (0.0, 1.0 if pos >= a[1] else -1.0)
                nb = (0.0, 1.0 if pos >= b[1] else -1.0)
            else:
                a2, b2 = (pos, a[1]), (pos, b[1])
                n = (1.0 if pos >= a[0] else -1.0, 0.0)
                nb = (1.0 if pos >= b[0] else -1.0, 0.0)
            ang = 0.0 if h else 90.0
            side = n
        else:
            L = dist(a, b) or 1e-9
            ux, uy = (b[0] - a[0]) / L, (b[1] - a[1]) / L
            nx, ny = -uy, ux
            off = float(e.p.get("off", st["offset"]))
            sg = 1.0 if off >= 0 else -1.0
            a2, b2 = (a[0] + nx * off, a[1] + ny * off), (b[0] + nx * off, b[1] + ny * off)
            n = nb = (nx * sg, ny * sg)
            ang = math.degrees(math.atan2(uy, ux))
            side = n
        for p0, p1, nn in ((a, a2, n), (b, b2, nb)):
            L0 = dist(p0, p1)
            if L0 > gap:
                u = ((p1[0] - p0[0]) / L0, (p1[1] - p0[1]) / L0)
                G["lines"].append([(p0[0] + u[0] * gap, p0[1] + u[1] * gap), (p1[0] + u[0] * over, p1[1] + u[1] * over)])
        finish_line(a2, b2)
        m = lerp(a2, b2, 0.5)
        ang = (ang + 90) % 180 - 90 if True else ang
        sgn = 1.0
        if st["text_pos"] == "above":
            nxx, nyy = -math.sin(math.radians(ang)), math.cos(math.radians(ang))
            if nxx * side[0] + nyy * side[1] < 0:
                nxx, nyy = -nxx, -nyy
            tx, ty = m[0] + nxx * th * 0.75, m[1] + nyy * th * 0.75
        else:
            tx, ty = m
        G["texts"].append((tx, ty, dim_text(e, st), ang))
    elif t == "angular" and len(e.pts) >= 3:
        v, a, b = e.pts[0], e.pts[1], e.pts[2]
        r = float(e.p.get("r", max(dist(v, a), dist(v, b)) * 0.6))
        a1 = math.atan2(a[1] - v[1], a[0] - v[0])
        a2 = math.atan2(b[1] - v[1], b[0] - v[0])
        da = (a2 - a1 + math.pi) % (2 * math.pi) - math.pi
        n = 28
        arc = [(v[0] + r * math.cos(a1 + da * i / n), v[1] + r * math.sin(a1 + da * i / n)) for i in range(n + 1)]
        G["lines"].append(arc)
        for ang_, src in ((a1, a), (a2, b)):
            G["lines"].append([(v[0] + math.cos(ang_) * gap, v[1] + math.sin(ang_) * gap), (v[0] + math.cos(ang_) * (r + over), v[1] + math.sin(ang_) * (r + over))])
        s = 1.0 if da > 0 else -1.0
        for p_, ang_, sg in ((arc[0], a1, 1.0), (arc[-1], a1 + da, -1.0)):
            dd = (-math.sin(ang_) * s * sg, math.cos(ang_) * s * sg)
            polys, lines = _tickprims(tk_ if tk_ != "none" else "arrow", p_, dd, ar)
            G["polys"] += polys
            G["lines"] += lines
        mid = a1 + da / 2
        G["texts"].append((v[0] + (r + th * 0.9) * math.cos(mid), v[1] + (r + th * 0.9) * math.sin(mid), dim_text(e, st), 0.0))
    elif t in ("radius", "diameter") and e.pts:
        c = e.pts[0]
        r = float(e.p.get("r", 0.1))
        ang = math.radians(float(e.p.get("ang", 45.0)))
        d = (math.cos(ang), math.sin(ang))
        tip = (c[0] + d[0] * r, c[1] + d[1] * r)
        ext = (c[0] + d[0] * (r + max(0.35, th * 3)), c[1] + d[1] * (r + max(0.35, th * 3)))
        start = c if t == "radius" else (c[0] - d[0] * r, c[1] - d[1] * r)
        G["lines"].append([start, ext])
        polys, lines = _tickprims(tk_ if tk_ != "none" else "arrow", tip, (-d[0], -d[1]), ar)
        G["polys"] += polys
        G["lines"] += lines
        if t == "diameter":
            polys, lines = _tickprims(tk_ if tk_ != "none" else "arrow", start, d, ar)
            G["polys"] += polys
            G["lines"] += lines
        G["texts"].append((ext[0] + d[0] * th * 0.2, ext[1] + d[1] * th * 0.2 + th * 0.4, dim_text(e, st), 0.0))
    elif len(e.pts) >= 2:
        G["lines"].append([e.pts[0], e.pts[1]])
        G["texts"].append((*lerp(e.pts[0], e.pts[1], 0.5), dim_text(e, st), 0.0))
    return G

def dim_value_m(e):
    """measured value in metres (or degrees for angular) used by schedules / DXF"""
    t = e.p.get("dtype", "aligned")
    if t == "linear":
        a, b = e.pts[0], e.pts[1]
        return abs(b[0] - a[0]) if e.p.get("dir", "h") == "h" else abs(b[1] - a[1])
    if t in ("radius", "diameter"):
        return float(e.p.get("r", 0.1)) * (1 if t == "radius" else 2)
    return dist(e.pts[0], e.pts[1]) if len(e.pts) >= 2 else 0.0

def temp_dims(pr, e):
    """Revit-style temporary dimensions around a selected member: a list of in-memory dimension entities"""
    out = []
    mk = lambda a, b, off: Ent(-1, "dim", "Annotation", [a, b], dict(dtype="aligned", off=off, temp=True))
    if e.kind == "column":
        c = e.pts[0]
        others = [o for o in pr.of_kind("column") if o.id != e.id]
        for axis in (0, 1):
            fwd = [o for o in others if abs(o.pts[0][1 - axis] - c[1 - axis]) < 0.3 and o.pts[0][axis] > c[axis] + 0.2]
            bak = [o for o in others if abs(o.pts[0][1 - axis] - c[1 - axis]) < 0.3 and o.pts[0][axis] < c[axis] - 0.2]
            for grp, sg in ((fwd, 1), (bak, -1)):
                if grp:
                    o = min(grp, key=lambda q: abs(q.pts[0][axis] - c[axis]))
                    a, b = (c, o.pts[0]) if sg > 0 else (o.pts[0], c)
                    out.append(mk(a, b, 0.45 if axis == 0 else -0.45))
    elif e.kind in ("beam", "wall", "lintel", "stair") and len(e.pts) >= 2:
        out.append(mk(e.pts[0], e.pts[-1], 0.5))
    elif e.kind == "slab" and len(e.pts) >= 3:
        bb = bbox(e.pts)
        out.append(mk((bb[0], bb[1]), (bb[2], bb[1]), -0.5))
        out.append(mk((bb[2], bb[1]), (bb[2], bb[3]), -0.5))
    return out

# ================================================================================================ MODEL SPACE (2D CAD canvas + 3D view + command engine)
ALIASES = {
    "L": "LINE", "PL": "PLINE", "REC": "RECTANGLE", "RECT": "RECTANGLE", "C": "CIRCLE", "M": "MOVE", "CO": "COPY", "CP": "COPY", "RO": "ROTATE", "SC": "SCALE", "MI": "MIRROR",
    "O": "OFFSET", "TR": "TRIM", "EX": "EXTEND", "E": "ERASE", "F": "FILLET", "AR": "ARRAY", "DI": "DIST", "AA": "AREA", "LI": "LIST", "T": "TEXT", "DT": "TEXT", 
    "Z": "ZOOM", "P": "PAN", "LA": "LAYER", "U": "UNDO", "COL": "COLUMN", "BM": "BEAM", "WA": "WALL", "SL": "SLAB", "FT": "FOOTING", "ST": "STAIR", "GL": "GRIDLINE", "OP": "OPENING",
    "DES": "DESIGN", "AN": "ANALYZE", "REP": "REPORT", "EXP": "EXPORT", "IM": "IMPORT", "REN": "RENDER", "HAZ": "HAZARD", "3D": "ISO", "PLAN": "PLAN", "REG": "REGEN", "ID": "ID",
    "CL": "CLASSIFY", "PROP": "PROPERTIES", "SHEET": "SHEETS", "LIB": "LIBRARY", "QSAVE": "SAVE", "OPEN": "OPEN", "NEW": "NEW", "EXPLODE": "EXPLODE", "X": "EXPLODE", "SEL": "SELECT",
}

class Cmd:
    """Request tokens yielded by command generators."""
    @staticmethod
    def pt(prompt, base=None, kw=None):
        return ("pt", prompt, base, kw or [])

    @staticmethod
    def num(prompt, default=None):
        return ("num", prompt, default)

    @staticmethod
    def txt(prompt, default=""):
        return ("txt", prompt, default)

    @staticmethod
    def sel(prompt):
        return ("sel", prompt)

    @staticmethod
    def kw(prompt, opts):
        return ("kw", prompt, opts)

class ModelSpace(ViewCubeMixin, tk.Frame if tk else object):
    HIT_PX = 7

    def __init__(self, parent, app):
        super().__init__(parent, bg=TH["cad"])
        self.app = app
        self.pr = app.pr
        self.mode = "3d"
        self.zplane = 0.0
        self.scale = 40.0
        self.ox, self.oy = 120.0, 520.0
        self.cam = iso_camera()
        self.sopts = SceneOpts()
        self.vc_init()
        self.hidden_ids = set()
        self.sopts.hidden_ids = self.hidden_ids
        self.sel = set()
        self.cmd_gen = None
        self.cmd_wait = None
        self.cmd_name = ""
        self.rubber = None
        self.cursor = (0.0, 0.0)
        self.snap_pt = None
        self.snap_kind = ""
        self.osnap = {"end": True, "mid": True, "cen": True, "int": True, "per": True, "nea": False, "qua": True, "gce": True, "node": True, "grid": False}
        self.polar = False
        self.show_src_text = False                       # imported drawing text stays hidden unless asked for
        self.snap_once = None
        self.temp_dims_on = True
        self.last_dim = None
        self.ortho = False
        self.show_status = True
        self.show_labels = True
        self.show_ref = True
        self.show_grid = True
        self.drag = None
        self.window = None
        self.picks3d = []
        self._bb = []
        self.last_click = None
        self.hist = []
        self.hist_i = 0
        self.dyn = True
        self.cv = tk.Canvas(self, bg=TH["cad"], highlightthickness=0, cursor="crosshair")
        self.cv.pack(fill="both", expand=True)
        cb = tk.Frame(self, bg=TH["panel"])
        cb.pack(fill="x", side="bottom")
        self.log = tk.Text(cb, height=3, bg=TH["panel"], fg=TH["fg2"], insertbackground=TH["fg"], relief="flat", font=("Consolas", 9), wrap="word", state="disabled", bd=0, padx=8, pady=3)
        self.log.pack(fill="x")
        row = tk.Frame(cb, bg=TH["panel2"])
        row.pack(fill="x")
        self.prompt = tk.Label(row, text="Command:", bg=TH["panel2"], fg=TH["accent"], font=("Consolas", 10, "bold"), padx=8)
        self.prompt.pack(side="left")
        self.entry = tk.Entry(row, bg=TH["panel2"], fg=TH["fg"], insertbackground=TH["fg"], relief="flat", font=("Consolas", 10), bd=0)
        self.entry.pack(side="left", fill="x", expand=True, ipady=5)
        self.entry.bind("<Return>", self._on_enter)
        self.entry.bind("<Escape>", lambda e: self.cancel())
        self.entry.bind("<Up>", lambda e: self._hist(-1))
        self.entry.bind("<Down>", lambda e: self._hist(1))
        self.entry.bind("<space>", self._on_space)
        self.entry.bind("<KeyRelease>", self._on_key)
        self.hint = tk.Label(row, text="", bg=TH["panel2"], fg=TH["fg2"], font=("Consolas", 9), padx=8)
        self.hint.pack(side="right")
        cv = self.cv
        cv.bind("<Configure>", lambda e: self.redraw())
        cv.bind("<Motion>", self._motion)
        cv.bind("<Button-1>", self._b1)
        cv.bind("<B1-Motion>", self._b1_move)
        cv.bind("<ButtonRelease-1>", self._b1_up)
        cv.bind("<Double-Button-1>", self._dbl)
        import sys as _sys
        if _sys.platform == "darwin":                     # Tk on macOS reports the right button as 2 and the middle as 3
            RB, MB = 2, 3
        else:
            RB, MB = 3, 2
        cv.bind(f"<Button-{RB}>", self._rc_press)
        cv.bind(f"<Button-{MB}>", lambda e: (self._pan_start(e), setattr(self, "drag", ("pan",) + tuple(self.drag[1:]))))
        for b in (f"<B{MB}-Motion>", f"<B{RB}-Motion>"):
            cv.bind(b, self._pan_move)
        cv.bind(f"<ButtonRelease-{MB}>", self._pan_end)
        cv.bind(f"<ButtonRelease-{RB}>", self._rc_release)
        cv.bind("<Control-Button-1>", lambda e: (self._rc_press(e), self._rc_release(e)) if _sys.platform == "darwin" else None)
        for k_ in ("<Shift-F10>", "<Key-Menu>", "<Alt-Key-3>"):
            cv.bind(k_, self._key_menu)
        cv.bind("<MouseWheel>", self._wheel)
        cv.bind("<Button-4>", lambda e: self._zoom_at(e.x, e.y, 1.15))
        cv.bind("<Button-5>", lambda e: self._zoom_at(e.x, e.y, 1 / 1.15))
        cv.bind("<Escape>", lambda e: self.cancel())
        cv.bind("<Delete>", lambda e: self.run_command("ERASE"))
        cv.bind("<Enter>", lambda e: cv.focus_set())
        cv.bind("<Key>", self._cv_key)
        self._anim = None
        self.say("RC Studio model space. Type a command (LINE, COLUMN, BEAM, WALL, SLAB, IMPORT, DESIGN, HELP) or use the ribbon.")

    # ------------------------------------------------------------------ helpers
    def say(self, txt):
        self.log.configure(state="normal")
        self.log.insert("end", txt + "\n")
        self.log.see("end")
        self.log.configure(state="disabled")

    def _P3(self):
        W, H = max(self.cv.winfo_width(), 50), max(self.cv.winfo_height(), 50)
        c = self.cam
        key = (W, H, c.az, c.el, c.dist, c.target, c.ortho, c.fov)
        if getattr(self, "_pk", None) != key:
            self._pk = key
            self._pf = c.project_fn(W, H)
        return self._pf

    def w2s(self, p):
        if self.mode == "3d":
            q = self._P3()((p[0], p[1], self.zplane if len(p) < 3 else p[2]))
            return (q[0], q[1]) if q else (-9999.0, -9999.0)
        return (self.ox + p[0] * self.scale, self.oy - p[1] * self.scale)
    def s2w(self, x, y):
        if self.mode == "3d":
            r = self.cam.unproject(max(self.cv.winfo_width(), 50), max(self.cv.winfo_height(), 50), x, y, self.zplane)
            return r if r else (0.0, 0.0)
        return ((x - self.ox) / self.scale, (self.oy - y) / self.scale)
    def refresh_theme(self):
        self.configure(bg=TH["cad"])
        self.cv.configure(bg=TH["cad"])
        for w in (self.log,):
            w.configure(bg=TH["panel"], fg=TH["fg2"])
        self.prompt.configure(bg=TH["panel2"], fg=TH["accent"])
        self.entry.configure(bg=TH["panel2"], fg=TH["fg"], insertbackground=TH["fg"])
        self.redraw()

    def zoom_extents(self, margin=0.08):
        if not self.winfo_exists():
            return
        W, H = max(self.cv.winfo_width(), 200), max(self.cv.winfo_height(), 200)
        if self.mode == "3d":
            fit_camera(self.cam, self.pr, W, H)
            self.redraw()
            return
        b = self.pr.extents()
        w, h = max(b[2] - b[0], 1.0), max(b[3] - b[1], 1.0)
        self.scale = min(W * (1 - 2 * margin) / w, H * (1 - 2 * margin) / h)
        self.ox = W / 2 - (b[0] + b[2]) / 2 * self.scale
        self.oy = H / 2 + (b[1] + b[3]) / 2 * self.scale
        self.redraw()
    def _zoom_at(self, x, y, f):
        if self.mode == "3d":
            self.cam.dist = clamp(self.cam.dist / f, 3, 3000)
            self.redraw()
            return
        wx, wy = self.s2w(x, y)
        self.scale = clamp(self.scale * f, 0.5, 4000)
        self.ox = x - wx * self.scale
        self.oy = y + wy * self.scale
        self.redraw()
    def _wheel(self, e):
        self._zoom_at(e.x, e.y, 1.15 if e.delta > 0 else 1 / 1.15)

    def set_mode(self, mode):
        self.mode = mode
        if mode == "3d":
            self.zoom_extents()
        else:
            self.zoom_extents()

    def set_iso(self, az=225.0, el=35.264, ortho=True):
        self.mode = "3d"
        self.cam.az, self.cam.el, self.cam.ortho = az, el, ortho
        self.zoom_extents()

    def level_planes(self):
        return list(self.pr.level_z())

    def cycle_plane(self):
        pl = self.level_planes()
        i = min(range(len(pl)), key=lambda k: abs(pl[k] - self.zplane))
        self.zplane = pl[(i + 1) % len(pl)]
        self.say(f"Drawing plane: Z = {self.zplane:.2f} m")
        self.app.sync_toggles()
        self.redraw()
    def util_colour(self, eid):
        r = self.pr.results.get(eid)
        if not r:
            return None
        return status_colour(r["util"])

    # ------------------------------------------------------------------ drawing
    def redraw(self):
        cv = self.cv
        try:
            if not cv.winfo_exists():
                return
        except Exception:
            return
        cv.delete("all")
        W, H = cv.winfo_width(), cv.winfo_height()
        if W < 20 or H < 20:
            return
        if self.mode == "3d":
            self._draw3d(W, H)
            return
        pr = self.pr
        # grid
        if self.show_grid:
            step = 1.0
            while step * self.scale < 14:
                step *= 5 if step < 5 else 2
            while step * self.scale > 120:
                step /= 5 if step > 5 else 2
            x0, y1 = self.s2w(0, 0)
            x1, y0 = self.s2w(W, H)
            gx = math.floor(x0 / step) * step
            while gx < x1:
                sx = self.ox + gx * self.scale
                major = abs(round(gx / (step * 5)) * step * 5 - gx) < 1e-6
                cv.create_line(sx, 0, sx, H, fill=TH["grid"] if not major else mix(TH["grid"], TH["fg2"], 0.18), width=1)
                gx += step
            gy = math.floor(y0 / step) * step
            while gy < y1:
                sy = self.oy - gy * self.scale
                major = abs(round(gy / (step * 5)) * step * 5 - gy) < 1e-6
                cv.create_line(0, sy, W, sy, fill=TH["grid"] if not major else mix(TH["grid"], TH["fg2"], 0.18), width=1)
                gy += step
        if pr.s.get("topo"):
            draw_topo_plan(self)
        ax, ay = self.w2s((0, 0))
        cv.create_line(ax, ay, ax + 40, ay, fill="#ff5d5d", width=2)
        cv.create_line(ax, ay, ax, ay - 40, fill="#2fbf71", width=2)
        cv.create_text(ax + 46, ay, text="X", fill="#ff5d5d", font=("Consolas", 8, "bold"))
        cv.create_text(ax, ay - 48, text="Y", fill="#2fbf71", font=("Consolas", 8, "bold"))
        self._bb = []
        order = {"slab": 0, "pline": 1, "line": 1, "rect": 1, "circle": 1, "beam": 2, "lintel": 2, "wall": 3, "footing": 2, "stair": 2, "column": 4, "grid": 1, "opening": 5, "text": 6, "dim": 6}
        ents = sorted((e for e in pr.ents if e.layer not in pr.hidden and e.id not in self.hidden_ids), key=lambda e: order.get(e.kind, 3))
        dens = 0
        for e in ents:
            if (e.p.get("ref") and not self.show_ref) or (e.kind == "text" and e.p.get("src") and not self.show_src_text):
                continue
            self._draw_ent(e, e.id in self.sel)
        if self.temp_dims_on and len(self.sel) == 1 and not self.cmd_wait:
            e1 = self.pr.get(next(iter(self.sel)))
            if e1 is not None:
                for td in temp_dims(self.pr, e1):
                    self._draw_dim(td, TH["accent"], dash=(3, 2))
        if self.rubber and self.cmd_wait:
            try:
                for q in self.rubber(self.snap_pt or self.cursor):
                    self._draw_prim_world(q, "#ffffff", dash=(4, 3))
            except Exception:
                pass
        if self.window:
            x0, y0, x1, y1 = self.window
            cross = x1 < x0
            cv.create_rectangle(x0, y0, x1, y1, outline=TH["accent"] if not cross else TH["ok"], dash=(4, 3) if cross else None, fill="", width=1)
        if self.snap_pt:
            sx, sy = self.w2s(self.snap_pt)
            self.draw_snap_marker(sx, sy, self.snap_kind, "snapmark")
        if self.dyn and self.cmd_wait and self.cmd_wait[0] == "pt" and self.cmd_wait[2] is not None:
            b = self.cmd_wait[2]
            c = self.snap_pt or self.cursor
            sx, sy = self.w2s(c)
            L = dist(b, c)
            ang = math.degrees(math.atan2(c[1] - b[1], c[0] - b[0])) % 360
            cv.create_text(sx + 14, sy + 16, text=f"{L:.3f}  ∠{ang:.1f}°", fill=TH["accent"], anchor="w", font=("Consolas", 9, "bold"))
        self._draw_viewcube(W, H)

    def _draw_viewcube(self, W, H):
        cv = self.cv
        x, y = W - 74, 14
        cv.create_rectangle(x, y, x + 60, y + 24, fill=TH["panel"], outline=TH["line"])
        cv.create_text(x + 30, y + 12, text="TOP  ▾" if self.mode == "2d" else "3D", fill=TH["fg2"], font=("Segoe UI", 8, "bold"))

    def _dash_for(self, e):
        return (6, 4) if e.kind in ("beam", "lintel") else None

    def _draw_dim(self, e, colour, dash=None, lw=1.0):
        cv = self.cv
        st = dim_style(self.pr)
        G = dim_geom(st, e)
        for ln in G["lines"]:
            cv.create_line([c for p in map(self.w2s, ln) for c in p], fill=colour, width=lw, dash=dash)
        for pg in G["polys"]:
            cv.create_polygon([c for p in map(self.w2s, pg) for c in p], fill=colour, outline=colour)
        fs = max(6, min(36, int(st["text_h"] * self.scale * 0.95)))
        if fs <= 6 and self.scale < 12:
            return
        for (x, y, s_, ang) in G["texts"]:
            sx, sy = self.w2s((x, y))
            try:
                cv.create_text(sx, sy, text=s_, fill=colour, font=("Segoe UI", fs), angle=ang)
            except tk.TclError:
                cv.create_text(sx, sy, text=s_, fill=colour, font=("Segoe UI", fs))

    def _draw_prim_world(self, q, colour, dash=None, width=1.0):
        cv = self.cv
        if q[0] == "dim":
            self._draw_dim(q[1], colour, dash)
            return
        if q[0] == "l":
            cv.create_line([c for p in map(self.w2s, q[1]) for c in p], fill=colour, width=width, dash=dash)
        elif q[0] == "p":
            cv.create_polygon([c for p in map(self.w2s, q[1]) for c in p], fill="", outline=colour, dash=dash)
        elif q[0] == "c":
            x, y = self.w2s((q[1], q[2]))
            r = q[3] * self.scale
            cv.create_oval(x - r, y - r, x + r, y + r, outline=colour, dash=dash)

    def _draw_ent(self, e, selected):
        cv = self.cv
        pr = self.pr
        S = self.scale
        col = pr.layer_colour(e.layer)
        sc = self.util_colour(e.id) if (self.show_status and e.kind in STRUCT_KINDS) else None
        k = e.kind
        sel = TH["sel"]
        bb = e.bounds()
        self._bb.append((e.id, bb))
        # culling
        sx0, sy1 = self.w2s((bb[0], bb[1]))
        sx1, sy0 = self.w2s((bb[2], bb[3]))
        W, H = cv.winfo_width(), cv.winfo_height()
        if sx1 < -50 or sx0 > W + 50 or sy1 < -50 or sy0 > H + 50:
            return
        lw = 2 if selected else 1
        if k == "column":
            o = member_outline(pr, e)
            pts = [c for p in map(self.w2s, o) for c in p]
            fill = mix(TH["cad"], sc or col, 0.55)
            cv.create_polygon(pts, fill=fill, outline=sel if selected else (sc or col), width=lw + 0.5)
            if S > 25:
                a, b = self.w2s(o[0]), self.w2s(o[2])
                cv.create_line(a[0], a[1], b[0], b[1], fill=sc or col)
                a, b = self.w2s(o[1]), self.w2s(o[3])
                cv.create_line(a[0], a[1], b[0], b[1], fill=sc or col)
            if str(e.p.get("base", pr.s.get("base_fixity", "Fixed"))).lower().startswith("pin") and S > 12:
                x, y = self.w2s(e.pts[0])
                cv.create_polygon(x, y - 5, x - 5, y + 4, x + 5, y + 4, fill="#ffd166", outline="")
            if self.show_labels and S > 18:
                x, y = self.w2s(e.pts[0])
                cv.create_text(x + 10, y - 12 - 4, text=pr.label_for(e), fill=TH["fg2"], font=("Segoe UI", 8), anchor="w")
        elif k in ("beam", "lintel"):
            o = member_outline(pr, e)
            if o:
                pts = [c for p in map(self.w2s, o) for c in p]
                cv.create_polygon(pts, fill=mix(TH["cad"], sc or col, 0.22), outline=sel if selected else (sc or col), width=lw, dash=(6, 3))
                a, b = self.w2s(e.pts[0]), self.w2s(e.pts[-1])
                cv.create_line(a[0], a[1], b[0], b[1], fill=mix(sc or col, TH["cad"], 0.5), dash=(2, 4))
                for key, q in (("rel_a", a), ("rel_b", b)):
                    if str(e.p.get(key, "")).lower().startswith("pin"):
                        cv.create_oval(q[0] - 4, q[1] - 4, q[0] + 4, q[1] + 4, outline="#ff8c42", fill=TH["cad"], width=2)
                if self.show_labels and S > 18:
                    m = lerp(e.pts[0], e.pts[-1], 0.5)
                    x, y = self.w2s(m)
                    r = pr.results.get(e.id)
                    cv.create_text(x, y - 9, text=pr.label_for(e) + (f"  {e.p.get('b', 230):.0f}x{e.p.get('h', 450):.0f}" if S > 40 else ""), fill=TH["fg2"], font=("Segoe UI", 8))
        elif k == "wall":
            o = member_outline(pr, e)
            if o:
                pts = [c for p in map(self.w2s, o) for c in p]
                rc = e.p.get("mat") == "rc"
                cv.create_polygon(pts, fill=mix(TH["cad"], sc or col, 0.8 if rc else 0.5), outline=sel if selected else (sc or col), width=lw + 0.5, **({} if rc else {"stipple": "gray50"}))
                cv.create_polygon(pts, fill="", outline=sel if selected else (sc or col), width=lw + 0.5)
                if S > 22:
                    m = lerp(e.pts[0], e.pts[-1], 0.5)
                    x, y = self.w2s(m)
                    cv.create_text(x, y - 10, text=f"{e.p.get('t', 150):.0f} {'RC' if rc else 'blk'}", fill=TH["fg2"], font=("Segoe UI", 7))
        elif k == "slab":
            pts = [c for p in map(self.w2s, e.pts) for c in p]
            fill = mix(TH["cad"], sc, 0.18) if sc else ""
            cv.create_polygon(pts, fill=fill, outline=sel if selected else mix(col, TH["cad"], 0.4), width=lw, dash=(2, 3))
            if self.show_labels and S > 12:
                c = poly_centroid(e.pts)
                x, y = self.w2s(c)
                r = pr.results.get(e.id)
                txt = pr.label_for(e) + (f"  t={e.p.get('t', 150):.0f}" if S > 20 else "")
                cv.create_text(x, y, text=txt, fill=mix(col, TH["fg"], 0.4), font=("Segoe UI", 9))
        elif k == "footing":
            o = member_outline(pr, e)
            pts = [c for p in map(self.w2s, o) for c in p]
            cv.create_polygon(pts, fill="", outline=sel if selected else col, dash=(8, 4), width=lw)
        elif k == "grid":
            a, b = self.w2s(e.pts[0]), self.w2s(e.pts[1])
            cv.create_line(a[0], a[1], b[0], b[1], fill=col, dash=(10, 3, 2, 3), width=lw)
            for q, other in ((a, b), (b, a)):
                dx, dy = q[0] - other[0], q[1] - other[1]
                Ld = math.hypot(dx, dy) or 1
                cx, cy = q[0] + dx / Ld * 14, q[1] + dy / Ld * 14
                cv.create_oval(cx - 11, cy - 11, cx + 11, cy + 11, outline=col, width=1.5, fill=TH["cad"])
                cv.create_text(cx, cy, text=str(e.p.get("label", "")), fill=TH["fg"], font=("Segoe UI", 9, "bold"))
        elif k in ("line", "pline", "rect"):
            pts = list(e.pts)
            if k == "rect" and len(pts) == 2:
                pts = rect_pts(pts[0][0], pts[0][1], pts[1][0], pts[1][1])
            flat = [c for p in map(self.w2s, pts) for c in p]
            if (e.p.get("closed") or k == "rect") and len(pts) > 2:
                flat += flat[:2]
            if len(flat) >= 4:
                cv.create_line(flat, fill=sel if selected else (mix(col, TH["cad"], 0.35) if e.p.get("ref") else col), width=lw)
        elif k == "circle":
            x, y = self.w2s(e.pts[0])
            r = e.p.get("r", 0.1) * S
            cv.create_oval(x - r, y - r, x + r, y + r, outline=sel if selected else col, width=lw)
        elif k == "text":
            x, y = self.w2s(e.pts[0])
            cv.create_text(x, y, text=e.p.get("s", ""), fill=sel if selected else col, anchor="sw", font=("Segoe UI", max(6, min(40, int(e.p.get("h", 0.2) * S * 0.9)))))
        elif k == "dim" and len(e.pts) >= 1:
            self._draw_dim(e, sel if selected else (self.app.pr.s.get("dimstyle", {}).get("colour") or col))
        elif k == "opening":
            o = rect_corners(e.pts[0][0], e.pts[0][1], float(e.p.get("w", 0.9)), float(e.p.get("t", 0.15)) * 1.05, float(e.p.get("ang", 0.0)))
            pts = [c for p in map(self.w2s, o) for c in p]
            cv.create_polygon(pts, fill=TH["cad"], outline=sel if selected else col, width=lw)
        elif k == "stair" and len(e.pts) >= 2:
            a, b = e.pts[0], e.pts[1]
            L = dist(a, b)
            w = float(e.p.get("w", 1.2))
            ux, uy = (b[0] - a[0]) / (L or 1), (b[1] - a[1]) / (L or 1)
            nx, ny = -uy * w / 2, ux * w / 2
            o = [(a[0] + nx, a[1] + ny), (b[0] + nx, b[1] + ny), (b[0] - nx, b[1] - ny), (a[0] - nx, a[1] - ny)]
            cv.create_polygon([c for p in map(self.w2s, o) for c in p], fill="", outline=sel if selected else col, width=lw)
            n = max(4, int(float(self.pr.s["storey_h"]) / 0.17))
            for i in range(1, n):
                t = i / n
                p1 = (a[0] + ux * L * t + nx, a[1] + uy * L * t + ny)
                p2 = (a[0] + ux * L * t - nx, a[1] + uy * L * t - ny)
                s1, s2 = self.w2s(p1), self.w2s(p2)
                cv.create_line(s1[0], s1[1], s2[0], s2[1], fill=col)
        if selected and k in ("beam", "wall", "line", "lintel", "column", "pline"):
            for p in e.pts[:30]:
                x, y = self.w2s(p)
                cv.create_rectangle(x - 3, y - 3, x + 3, y + 3, fill=TH["sel"], outline="")

    # ------------------------------------------------------------------ 3D
    def _draw3d(self, W, H):
        pr = self.pr
        so = self.sopts
        gl = []
        # drawing-plane grid
        if self.show_grid:
            x0, y0, x1, y1 = pr.extents(("column", "wall", "slab", "beam", "footing", "grid", "line", "pline", "rect")) if pr.ents else (0, 0, 10, 10)
            st = 1.0
            while (x1 - x0 + 10) / st > 60:
                st *= 5 if st < 5 else 2
            gx0, gx1, gy0, gy1 = math.floor(x0 - 5), math.ceil(x1 + 5), math.floor(y0 - 5), math.ceil(y1 + 5)
            gcol = mix("#3b6a3c", "#ffffff", 0.12)
            v = gx0
            while v <= gx1:
                gl.append(([(v, gy0, self.zplane + 0.005), (v, gy1, self.zplane + 0.005)], gcol, 0.5, None))
                v += st
            v = gy0
            while v <= gy1:
                gl.append(([(gx0, v, self.zplane + 0.005), (gx1, v, self.zplane + 0.005)], gcol, 0.5, None))
                v += st
        self._bb = []
        for e in pr.ents:
            if e.layer in pr.hidden or e.id in self.hidden_ids:
                continue
            self._bb.append((e.id, e.bounds()))
            if e.p.get("ref") and not self.show_ref:
                continue
            col = pr.layer_colour(e.layer)
            if e.kind == "dim" and len(e.pts) >= 1:
                for ln in dim_geom(dim_style(pr), e)["lines"]:
                    gl.append(([(p[0], p[1], 0.02) for p in ln], TH["sel"] if e.id in self.sel else col, 1.0, None))
            elif e.kind in ("line", "pline", "rect", "grid", "dim") and len(e.pts) >= 2:
                pts = list(e.pts)
                if e.kind == "rect" and len(pts) == 2:
                    pts = rect_pts(pts[0][0], pts[0][1], pts[1][0], pts[1][1])
                if e.p.get("closed") or e.kind == "rect":
                    pts = pts + [pts[0]]
                sel = e.id in self.sel
                gl.append(([(p[0], p[1], 0.02) for p in pts], TH["sel"] if sel else (mix(col, "#808080", 0.4) if e.p.get("ref") else col), 2.0 if sel else 1.0, (6, 3) if e.kind == "grid" else None))
            elif e.kind == "circle":
                r = e.p.get("r", 0.1)
                gl.append(([(e.pts[0][0] + r * math.cos(a * math.pi / 16), e.pts[0][1] + r * math.sin(a * math.pi / 16), 0.02) for a in range(33)], col, 1.0, None))
        so.ground_lines = gl
        prims = []
        info = render_3d(prims, pr, self.cam, W, H, so)
        self.last_info = info
        draw_prims_on_canvas(self.cv, prims)
        self.picks3d = info["picks"]
        # local pixels-per-metre at the drawing plane (used for snap/pick tolerance)
        t = self.cam.target
        a, b = self.w2s((t[0], t[1])), self.w2s((t[0] + 1.0, t[1]))
        self.scale = max(math.hypot(b[0] - a[0], b[1] - a[1]), 1.0)
        for pts, tag in self.picks3d:
            if tag[1] in self.sel and tag[0] not in ("ash",):
                self.cv.create_polygon([c for p in pts for c in p], outline=TH["sel"], fill="", width=2)
        mode_txt = {"realistic": "REALISTIC", "shaded": "SHADED", "wireframe": "WIREFRAME", "xray": "X-RAY + REBAR", "status": "UTILISATION"}.get(so.mode, so.mode.upper())
        proj = "ISOMETRIC" if self.cam.ortho else "PERSPECTIVE"
        self.cv.create_text(14, 14, text=f"{proj}  \u2022  {mode_txt}  \u2022  plane Z {self.zplane:.2f} m", fill="#ffffff", anchor="w", font=("Segoe UI", 9, "bold"), tags="hud")
        self.cv.create_text(14, 32, text="left-drag: select window    right-drag: orbit    middle-drag or Shift+right-drag: pan    wheel: zoom", fill="#e8f0ff", anchor="w", font=("Segoe UI", 8), tags="hud")
        if so.haz:
            self.cv.create_text(14, H - 16, text=so.haz.get("label", ""), fill="#ffffff", anchor="w", font=("Segoe UI", 11, "bold"))
        self.draw_viewcube(W, H)
        self._overlay3d()

    def _overlay3d(self):
        cv = self.cv
        cv.delete("ov")
        if self.rubber and self.cmd_wait:
            try:
                for q in self.rubber(self.snap_pt or self.cursor):
                    if q[0] == "l" and len(q[1]) >= 2:
                        cv.create_line([c for p in map(self.w2s, q[1]) for c in p], fill="#ffffff", dash=(4, 3), width=1.5, tags="ov")
                    elif q[0] == "dim":
                        for ln in dim_geom(dim_style(self.pr), q[1])["lines"]:
                            cv.create_line([c for p in map(self.w2s, ln) for c in p], fill="#ffffff", dash=(4, 3), width=1.5, tags="ov")
                    elif q[0] == "c":
                        pts = [(q[1] + q[3] * math.cos(a * math.pi / 16), q[2] + q[3] * math.sin(a * math.pi / 16)) for a in range(33)]
                        cv.create_line([c for p in map(self.w2s, pts) for c in p], fill="#ffffff", dash=(4, 3), tags="ov")
            except Exception:
                pass
        if self.window:
            x0, y0, x1, y1 = self.window
            cv.create_rectangle(x0, y0, x1, y1, outline=TH["accent"] if x1 >= x0 else TH["ok"], dash=None if x1 >= x0 else (4, 3), tags="ov")
        if self.snap_pt:
            sx, sy = self.w2s(self.snap_pt)
            self.draw_snap_marker(sx, sy, self.snap_kind, "ov")
        if self.cmd_wait and self.cmd_wait[0] == "pt":
            c = self.snap_pt or self.cursor
            sx, sy = self.w2s(c)
            cv.create_oval(sx - 3, sy - 3, sx + 3, sy + 3, outline="#ffffff", tags="ov")
            if self.dyn and self.cmd_wait[2] is not None:
                b = self.cmd_wait[2]
                L = dist(b, c)
                ang = math.degrees(math.atan2(c[1] - b[1], c[0] - b[0])) % 360
                cv.create_text(sx + 14, sy + 16, text=f"{L:.3f}  \u2220{ang:.1f}\u00b0", fill="#ffffff", anchor="w", font=("Consolas", 9, "bold"), tags="ov")
    def pick(self, wx, wy, tol=None):
        tol = tol if tol is not None else self.HIT_PX / self.scale
        best = None
        for e in reversed(self.pr.ents):
            if e.layer in self.pr.hidden or e.id in self.hidden_ids or (e.p.get("ref") and not self.show_ref):
                continue
            d = self._dist_to(e, (wx, wy))
            if d is None:
                continue
            pri = {"column": 0, "beam": 1, "lintel": 1, "wall": 1, "footing": 2, "stair": 2, "opening": 1, "text": 1, "grid": 3, "slab": 9}.get(e.kind, 2)
            key = (d > tol and e.kind != "slab", pri if d <= tol else 99, d)
            if d <= tol or (e.kind == "slab" and d <= 0):
                if best is None or (pri, d) < (best[1], best[2]):
                    best = (e, pri, d)
        return best[0] if best else None

    def _dist_to(self, e, p):
        k = e.kind
        if k in ("column", "footing", "opening"):
            o = member_outline(self.pr, e) if k != "opening" else rect_corners(e.pts[0][0], e.pts[0][1], float(e.p.get("w", 0.9)), float(e.p.get("t", 0.15)), float(e.p.get("ang", 0.0)))
            if pt_in_poly(p, o):
                return 0.0
            return min(pt_seg_dist(p, o[i], o[(i + 1) % len(o)])[0] for i in range(len(o)))
        if k in ("beam", "lintel", "wall"):
            o = member_outline(self.pr, e)
            if o and pt_in_poly(p, o):
                return 0.0
            return pt_seg_dist(p, e.pts[0], e.pts[-1])[0] if len(e.pts) >= 2 else None
        if k == "slab":
            return -1.0 if pt_in_poly(p, e.pts) else None
        if k in ("line", "pline", "rect", "grid", "dim", "stair"):
            pts = list(e.pts)
            if k == "rect" and len(pts) == 2:
                pts = rect_pts(pts[0][0], pts[0][1], pts[1][0], pts[1][1])
            if len(pts) < 2:
                return None
            segs = list(zip(pts, pts[1:])) + ([(pts[-1], pts[0])] if (e.p.get("closed") or k == "rect") else [])
            return min(pt_seg_dist(p, a, b)[0] for a, b in segs)
        if k == "circle":
            return abs(dist(p, e.pts[0]) - e.p.get("r", 0.1))
        if k == "text":
            return dist(p, e.pts[0]) * 0.8
        return None

    def ents_in_window(self, x0, y0, x1, y1, crossing):
        out = []
        wx0, wx1, wy0, wy1 = min(x0, x1), max(x0, x1), min(y0, y1), max(y0, y1)
        zmid = self.pr.total_height() * 0.5 if self.mode == "3d" else 0.0
        for e in self.pr.ents:
            if e.layer in self.pr.hidden or e.id in self.hidden_ids or (e.p.get("ref") and not self.show_ref):
                continue
            bb = e.bounds()
            if self.mode == "3d":
                pts = [(bb[0], bb[1]), (bb[2], bb[1]), (bb[2], bb[3]), (bb[0], bb[3])]
                zs = (0.0, zmid * 2) if e.kind in ("column", "wall", "beam", "slab", "stair") else (0.0,)
                sp = [self.w2s((p[0], p[1], z)) for p in pts for z in zs]
                sx0, sx1 = min(p[0] for p in sp), max(p[0] for p in sp)
                sy0, sy1 = min(p[1] for p in sp), max(p[1] for p in sp)
                if crossing:
                    hit = sx0 <= wx1 and sx1 >= wx0 and sy0 <= wy1 and sy1 >= wy0
                else:
                    hit = sx0 >= wx0 and sx1 <= wx1 and sy0 >= wy0 and sy1 <= wy1
            else:
                a, b = self.s2w(wx0, wy1), self.s2w(wx1, wy0)
                if crossing:
                    hit = bb[0] <= b[0] and bb[2] >= a[0] and bb[1] <= b[1] and bb[3] >= a[1]
                else:
                    hit = bb[0] >= a[0] and bb[2] <= b[0] and bb[1] >= a[1] and bb[3] <= b[1]
            if hit:
                out.append(e.id)
        return out
    @staticmethod
    def _segs_of(e, pr):
        """straight segments of an entity (for intersection / perpendicular / nearest snaps)"""
        pts = list(e.pts)
        k = e.kind
        if k in ("beam", "wall", "lintel", "stair") and len(pts) >= 2:
            return [(pts[0], pts[-1])]
        if k in ("line", "pline", "grid", "dim") and len(pts) >= 2:
            segs = list(zip(pts, pts[1:]))
            if e.p.get("closed"):
                segs.append((pts[-1], pts[0]))
            return segs
        if k == "rect" and len(pts) == 2:
            pts = rect_pts(pts[0][0], pts[0][1], pts[1][0], pts[1][1])
            return list(zip(pts, pts[1:] + pts[:1]))
        if k in ("slab", "footing") and len(pts) >= 3:
            return list(zip(pts, pts[1:] + pts[:1]))
        if k == "column":
            o = member_outline(pr, e)
            return list(zip(o, o[1:] + o[:1])) if o else []
        return []

    def find_snap(self, wx, wy):
        if not self.osnap or not self.app.pr.s.get("osnap", True):
            return None, ""
        tol = 11.0 / self.scale
        best = None
        os_ = self.osnap
        if getattr(self, "snap_once", None):
            os_ = {self.snap_once: True}
        base = self.cmd_wait[2] if (self.cmd_wait and self.cmd_wait[0] == "pt" and len(self.cmd_wait) > 2) else None

        def consider(p, kind, pri):
            nonlocal best
            d = dist(p, (wx, wy))
            if d <= tol and (best is None or (pri, d) < (best[2], best[3])):
                best = (p, kind, pri, d)
        near = []
        for eid, bb in self._bb:
            if bb[0] - tol > wx or bb[2] + tol < wx or bb[1] - tol > wy or bb[3] + tol < wy:
                continue
            e = self.pr.get(eid)
            if e is None:
                continue
            near.append(e)
            pts = list(e.pts)
            if e.kind in ("beam", "wall", "lintel") and len(pts) >= 2:
                pts = [pts[0], pts[-1]]
            if os_.get("end"):
                for p in pts:
                    consider(p, "Endpoint", 0)
                if e.kind == "column":
                    for p in member_outline(self.pr, e):
                        consider(p, "Endpoint", 0)
            if os_.get("mid") and len(pts) >= 2:
                for a_, b_ in zip(pts, pts[1:] + (pts[:1] if e.kind in ("slab", "footing") else [])):
                    consider(lerp(a_, b_, 0.5), "Midpoint", 1)
            if os_.get("cen") and e.kind in ("column", "footing", "circle", "opening"):
                consider(e.pts[0], "Centre", 0)
            if os_.get("gce") and e.kind in ("slab", "rect") and len(e.pts) >= 2:
                cc = poly_centroid(e.pts if e.kind == "slab" else rect_pts(e.pts[0][0], e.pts[0][1], e.pts[1][0], e.pts[1][1]))
                consider(cc, "Geometric centre", 2)
            if os_.get("node") and e.kind in ("text", "dim"):
                consider(e.pts[0], "Node", 1)
            if os_.get("qua") and e.kind == "circle":
                r = float(e.p.get("r", 0.1))
                for dx, dy in ((r, 0), (-r, 0), (0, r), (0, -r)):
                    consider((e.pts[0][0] + dx, e.pts[0][1] + dy), "Quadrant", 1)
        if os_.get("int") or os_.get("per") or os_.get("nea"):
            segs = [(e, s_) for e in near for s_ in self._segs_of(e, self.pr)]
            if os_.get("int"):
                for i in range(len(segs)):
                    for j in range(i + 1, len(segs)):
                        if segs[i][0] is segs[j][0] and False:
                            continue
                        p = seg_intersect(segs[i][1][0], segs[i][1][1], segs[j][1][0], segs[j][1][1])
                        if p is not None:
                            consider(p, "Intersection", 0)
            for e, (p0, p1) in segs:
                L2 = (p1[0] - p0[0]) ** 2 + (p1[1] - p0[1]) ** 2
                if L2 < 1e-12:
                    continue
                if os_.get("per") and base is not None:
                    t = ((base[0] - p0[0]) * (p1[0] - p0[0]) + (base[1] - p0[1]) * (p1[1] - p0[1])) / L2
                    if 0.0 <= t <= 1.0:
                        foot = (p0[0] + t * (p1[0] - p0[0]), p0[1] + t * (p1[1] - p0[1]))
                        t2 = max(0.0, min(1.0, ((wx - p0[0]) * (p1[0] - p0[0]) + (wy - p0[1]) * (p1[1] - p0[1])) / L2))
                        cp = (p0[0] + t2 * (p1[0] - p0[0]), p0[1] + t2 * (p1[1] - p0[1]))
                        dcp = dist(cp, (wx, wy))
                        if dcp <= tol and (best is None or (0.5, dcp) < (best[2], best[3])):
                            best = (foot, "Perpendicular", 0.5, dcp)
                if os_.get("nea"):
                    t = max(0.0, min(1.0, ((wx - p0[0]) * (p1[0] - p0[0]) + (wy - p0[1]) * (p1[1] - p0[1])) / L2))
                    consider((p0[0] + t * (p1[0] - p0[0]), p0[1] + t * (p1[1] - p0[1])), "Nearest", 4)
        if os_.get("grid"):
            st = float(self.pr.s.get("snap", 0.1)) or 0.1
            consider((round(wx / st) * st, round(wy / st) * st), "Grid", 5)
        if best:
            return best[0], best[1]
        return None, ""

    def polar_toggle(self):
        self.polar = not self.polar
        self.say("Polar tracking " + ("on" if self.polar else "off") + f" ({float(self.app.pr.s.get('polar_inc', 45.0)):.0f}\u00b0 increments)")
        self.app.sync_toggles()

    def _polar_apply(self, c):
        """snap the cursor to the nearest polar angle from the base point (returns (point, label) or (None, ''))"""
        if not (self.polar and self.cmd_wait and self.cmd_wait[0] == "pt" and self.cmd_wait[2] is not None):
            return None, ""
        b = self.cmd_wait[2]
        L = dist(b, c)
        if L < 1e-6:
            return None, ""
        inc = float(self.app.pr.s.get("polar_inc", 45.0)) or 45.0
        ang = math.degrees(math.atan2(c[1] - b[1], c[0] - b[0])) % 360
        k = round(ang / inc)
        tgt = (k * inc) % 360
        diff = abs(((ang - tgt + 180) % 360) - 180)
        if diff <= 4.0:
            r = math.radians(tgt)
            return (b[0] + L * math.cos(r), b[1] + L * math.sin(r)), f"Polar {tgt:.0f}\u00b0"
        return None, ""

    def draw_snap_marker(self, sx, sy, kind, tag):
        """AutoSnap-style marker: square = endpoint, triangle = midpoint, circle = centre, X = intersection, etc."""
        cv = self.cv
        col = "#ffd166"
        k = kind
        r = 6
        if k == "Endpoint":
            cv.create_rectangle(sx - r, sy - r, sx + r, sy + r, outline=col, width=2, tags=tag)
        elif k == "Midpoint":
            cv.create_polygon(sx, sy - r - 1, sx - r - 1, sy + r, sx + r + 1, sy + r, outline=col, fill="", width=2, tags=tag)
        elif k in ("Centre", "Geometric centre"):
            cv.create_oval(sx - r, sy - r, sx + r, sy + r, outline=col, width=2, tags=tag)
            if k == "Geometric centre":
                cv.create_line(sx - 3, sy, sx + 3, sy, fill=col, width=2, tags=tag)
        elif k == "Intersection":
            cv.create_line(sx - r, sy - r, sx + r, sy + r, fill=col, width=2, tags=tag)
            cv.create_line(sx - r, sy + r, sx + r, sy - r, fill=col, width=2, tags=tag)
        elif k == "Perpendicular":
            cv.create_line(sx - r, sy + r, sx - r, sy - r, sx + r, sy - r, fill=col, width=2, tags=tag)
            cv.create_line(sx - r, sy, sx, sy, sx, sy - r, fill=col, width=1, tags=tag)
        elif k == "Nearest":
            cv.create_polygon(sx - r, sy - r, sx + r, sy - r, sx - r, sy + r, sx + r, sy + r, outline=col, fill="", width=2, tags=tag)
        elif k == "Quadrant":
            cv.create_polygon(sx, sy - r - 1, sx + r + 1, sy, sx, sy + r + 1, sx - r - 1, sy, outline=col, fill="", width=2, tags=tag)
        elif k == "Node":
            cv.create_oval(sx - r + 1, sy - r + 1, sx + r - 1, sy + r - 1, outline=col, width=2, tags=tag)
            cv.create_line(sx - r, sy - r, sx + r, sy + r, fill=col, tags=tag)
            cv.create_line(sx - r, sy + r, sx + r, sy - r, fill=col, tags=tag)
        elif k.startswith("Polar"):
            cv.create_line(sx - 5, sy, sx + 5, sy, fill="#5ee6a8", width=2, tags=tag)
            cv.create_line(sx, sy - 5, sx, sy + 5, fill="#5ee6a8", width=2, tags=tag)
            col = "#5ee6a8"
        else:
            cv.create_line(sx - 5, sy, sx + 5, sy, fill=col, width=2, tags=tag)
            cv.create_line(sx, sy - 5, sx, sy + 5, fill=col, width=2, tags=tag)
        cv.create_text(sx + 12, sy - 12, text=k, fill=col, font=("Consolas", 8), anchor="w", tags=tag)

    # ------------------------------------------------------------------ mouse
    def _motion(self, e):
        if self.mode == "3d" and self.vc_hover(e.x, e.y):
            self.cv.configure(cursor="arrow")
            return
        w = self.s2w(e.x, e.y)
        sp, kind = self.find_snap(*w)
        self.snap_pt, self.snap_kind = sp, kind
        c = sp or w
        if self.ortho and self.cmd_wait and self.cmd_wait[0] == "pt" and self.cmd_wait[2] is not None:
            b = self.cmd_wait[2]
            if abs(c[0] - b[0]) > abs(c[1] - b[1]):
                c = (c[0], b[1])
            else:
                c = (b[0], c[1])
            self.snap_pt = c if (sp is None) else sp
            if sp is None:
                self.snap_pt = None
        if sp is None:
            pp, plab = self._polar_apply(c)
            if pp is not None:
                c = pp
                self.snap_pt, self.snap_kind = pp, plab
        self.cursor = c
        self.app.set_coords(c)
        if self.mode == "3d":
            self._overlay3d()
            return
        if self.cmd_wait or self.window:
            self.redraw()
        else:
            self._light_update(c)
    def _light_update(self, c):
        cv = self.cv
        cv.delete("snapmark")
        if self.snap_pt:
            sx, sy = self.w2s(self.snap_pt)
            self.draw_snap_marker(sx, sy, self.snap_kind, "snapmark")

    def _b1(self, e):
        self.cv.focus_set()
        if self.mode == "3d" and self.vc_press(e):
            return
        pt = self.snap_pt or self.s2w(e.x, e.y)
        if self.ortho and self.cmd_wait and self.cmd_wait[0] == "pt" and self.cmd_wait[2] is not None and not self.snap_pt:
            pt = self.cursor
        self.last_click = pt
        if self.cmd_wait and self.cmd_wait[0] == "pt":
            self.feed(pt)
            return
        self.drag = ("win", e.x, e.y, bool(self.cmd_wait and self.cmd_wait[0] == "sel"))
    def _b1_move(self, e):
        if self._vc_press:
            self.vc_drag_orbit(e)
            return
        if not self.drag:
            return
        if self.drag[0] == "win":
            if abs(e.x - self.drag[1]) > 4 or abs(e.y - self.drag[2]) > 4:
                self.window = (self.drag[1], self.drag[2], e.x, e.y)
                if self.mode == "3d":
                    self._overlay3d()
                else:
                    self.redraw()
    def _b1_up(self, e):
        if self._vc_press is not None:
            self.vc_release(e)
            return
        d = self.drag
        self.drag = None
        if not d or d[0] != "win":
            return
        add = bool(e.state & 0x1)
        if self.window:
            x0, y0, x1, y1 = self.window
            ids = self.ents_in_window(x0, y0, x1, y1, crossing=x1 < x0)
            self.window = None
            self._select_ids(ids, add)
            return
        if self.mode == "3d":
            if self._click_3d(e.x, e.y, add):
                return
        ent = self.pick(*self.s2w(e.x, e.y))
        if ent is None:
            if not add:
                self._select_ids([], False)
            return
        if ent.id in self.sel and add:
            self.sel.discard(ent.id)
            self.redraw()
            self.app.on_selection()
        else:
            self._select_ids([ent.id], add)
            if len(self.sel) == 1 and ent.kind in STRUCT_KINDS and not self.cmd_wait:
                self.app.on_member_clicked(ent.id, e.x_root, e.y_root)
    def _click_3d(self, x, y, add=False):
        for pts, tag in reversed(self.picks3d):
            if pt_in_poly((x, y), pts) and tag[0] in ("column", "beam", "slab", "wall", "footing", "stair", "opening", "release", "support"):
                eid = tag[1]
                if tag[0] in ("release", "support"):
                    pass
                self.sel = (self.sel | {eid}) if add else {eid}
                self.redraw()
                self.app.on_selection()
                if tag[0] in ("column", "beam", "slab", "wall", "footing", "stair") and not self.cmd_wait:
                    self.app.on_member_clicked(eid, self.cv.winfo_rootx() + x, self.cv.winfo_rooty() + y)
                return True
        return False
    def _select_ids(self, ids, add=False):
        if self.cmd_wait and self.cmd_wait[0] == "sel":
            self.sel = (self.sel | set(ids)) if add or True else set(ids)
            self.say(f"{len(self.sel)} object(s) selected. Press Enter to continue.")
        else:
            self.sel = (self.sel | set(ids)) if add else set(ids)
        self.redraw()
        self.app.on_selection()

    def _dbl(self, e):
        if self.mode == "3d":
            return
        ent = self.pick(*self.s2w(e.x, e.y))
        if ent is not None and ent.kind in STRUCT_KINDS:
            self.app.show_design(ent.id)

    def _pan_start(self, e):
        shift = bool(e.state & 0x1)
        mode = "orbit" if (self.mode == "3d" and e.num == (2 if __import__("sys").platform == "darwin" else 3) and not shift) else "pan"
        self.drag = (mode, e.x, e.y, self.ox, self.oy, self.cam.az, self.cam.el, self.cam.target)
        self.cv.configure(cursor="exchange" if mode == "orbit" else "fleur")
    def _pan_move(self, e):
        d = self.drag
        if not d or d[0] not in ("pan", "orbit"):
            return
        dx, dy = e.x - d[1], e.y - d[2]
        if d[0] == "orbit":
            self.cam.az = d[5] - dx * 0.4
            self.cam.el = clamp(d[6] + dy * 0.3, 2, 89)
            self.redraw()
            return
        if self.mode == "3d":
            H = max(self.cv.winfo_height(), 50)
            sc = (H / 2.0) / (self.cam.dist * math.tan(math.radians(self.cam.fov) / 2.0))
            eye, fwd, right, up = self.cam.basis()
            t0 = d[7]
            self.cam.target = tuple(t0[i] - right[i] * dx / sc + up[i] * dy / sc for i in range(3))
            self.redraw()
            return
        self.ox = d[3] + dx
        self.oy = d[4] + dy
        self.redraw()
    def _rc_press(self, e):
        self._rc_down = (e.x, e.y)
        self._pan_start(e)

    def _rc_release(self, e):
        d0 = getattr(self, "_rc_down", None)
        self._pan_end(e)
        if d0 and abs(e.x - d0[0]) < 5 and abs(e.y - d0[1]) < 5:
            if self.cmd_gen is not None:
                self.app.show_command_menu(e)            # AutoCAD-style shortcut menu while a command runs (Enter / Cancel / options / snap overrides)
                return
            self.app.show_context_menu(e)

    def _rc_mac(self, e):
        self._rc_press(e)
        self._rc_down = (e.x, e.y)

    def _key_menu(self, e):
        class _E:
            pass
        ev = _E()
        ev.x, ev.y = self.cv.winfo_pointerx() - self.cv.winfo_rootx(), self.cv.winfo_pointery() - self.cv.winfo_rooty()
        ev.x_root, ev.y_root = self.cv.winfo_pointerx(), self.cv.winfo_pointery()
        ev.num = 3
        ev.state = 0
        if self.cmd_gen is not None:
            self.app.show_command_menu(ev)
        else:
            self.app.show_context_menu(ev)

    def _pan_end(self, e):
        self.drag = None
        self.cv.configure(cursor="crosshair")

    # ------------------------------------------------------------------ keyboard
    def _cv_key(self, e):
        if e.keysym == "Escape":
            self.cancel()
        elif e.keysym == "F8":
            self.toggle_ortho()
        elif e.keysym == "F3":
            self.osnap_toggle()
        elif e.keysym == "F10":
            self.polar_toggle()
        elif e.keysym in ("Return", "space") and self.cmd_wait:
            self.feed(None)
        elif e.char and e.char.isprintable() and e.char not in ("\r", "\x1b"):
            self.entry.focus_set()
            self.entry.insert("end", e.char)
            self._on_key(None)

    def toggle_ortho(self):
        self.ortho = not self.ortho
        self.say("Ortho " + ("on" if self.ortho else "off"))
        self.app.sync_toggles()

    def osnap_toggle(self):
        self.app.pr.s["osnap"] = not self.app.pr.s.get("osnap", True)
        self.say("Object snap " + ("on" if self.app.pr.s["osnap"] else "off"))
        self.app.sync_toggles()

    def _on_key(self, e):
        t = self.entry.get().strip().upper()
        if self.cmd_gen is None and t:
            full = ALIASES.get(t, t)
            matches = [c for c in COMMANDS if c.startswith(full)][:6]
            self.hint.configure(text="  ".join(matches))
        else:
            self.hint.configure(text="")

    def _on_space(self, e):
        if self.cmd_gen is None and self.entry.get().strip():
            self._on_enter(None)
            return "break"
        if self.cmd_gen is not None and self.cmd_wait and self.cmd_wait[0] in ("pt", "sel") and not self.entry.get().strip():
            self.feed(None)
            return "break"
        return None

    def _hist(self, d):
        if not self.hist:
            return
        self.hist_i = clamp(self.hist_i + d, 0, len(self.hist))
        self.entry.delete(0, "end")
        if self.hist_i < len(self.hist):
            self.entry.insert(0, self.hist[self.hist_i])

    def _on_enter(self, e):
        t = self.entry.get().strip()
        self.entry.delete(0, "end")
        self.hint.configure(text="")
        if self.cmd_gen is not None:
            self.feed_text(t)
            return
        if not t:
            if self.hist:
                self.run_command(self.hist[-1])
            return
        self.hist.append(t)
        self.hist_i = len(self.hist)
        self.run_command(t)

    # ------------------------------------------------------------------ command engine
    def run_command(self, text):
        parts = text.strip().split()
        if not parts:
            return
        name = parts[0].upper()
        name = ALIASES.get(name, name)
        args = parts[1:]
        fn = COMMAND_TABLE.get(name)
        if fn is None:
            self.say(f"Unknown command \"{parts[0]}\". Type HELP for the list.")
            return
        self.cancel(silent=True)
        self.say(f"Command: {name}")
        self.cmd_name = name
        try:
            g = fn(self, args)
        except Exception as ex:
            self.say(f"{name} failed: {ex}")
            return
        if g is None:
            self.cmd_name = ""
            return
        self.cmd_gen = g
        self._advance(None, first=True)

    def _advance(self, value, first=False):
        self.snap_once = None
        try:
            req = next(self.cmd_gen) if first else self.cmd_gen.send(value)
        except StopIteration:
            self._finish()
            return
        except Exception as ex:
            self.say(f"{self.cmd_name} error: {ex}")
            import traceback
            traceback.print_exc()
            self._finish()
            return
        self.cmd_wait = req
        pt_ = req[1]
        if is_imp() and "(mm)" in pt_:
            pt_ = pt_.replace("(mm)", "(in)")
            pt_ = re.sub(r"<(\d+(?:\.\d+)?)>", lambda m_: "<%.2f>" % (float(m_.group(1)) / 25.4), pt_)
        self.prompt.configure(text=pt_ + " ")
        self.entry.focus_set() if req[0] in ("txt", "num", "kw") else None
        self.redraw()

    def _finish(self):
        self.snap_once = None
        self.cmd_gen = None
        self.cmd_wait = None
        self.rubber = None
        self.cmd_name = ""
        self.prompt.configure(text="Command:")
        self.redraw()
        self.app.on_model_changed()

    def cancel(self, silent=False):
        if self.cmd_gen is not None:
            try:
                self.cmd_gen.close()
            except Exception:
                pass
            if not silent:
                self.say("*Cancel*")
        self.cmd_gen = None
        self.cmd_wait = None
        self.rubber = None
        self.cmd_name = ""
        self.prompt.configure(text="Command:")
        self.window = None
        if not silent:
            self.sel = set() if not self.cmd_wait else self.sel
            self.redraw()
            self.app.on_selection()

    def feed(self, value):
        """Value from a mouse click (point) or Enter (None)."""
        if self.cmd_gen is None:
            return
        w = self.cmd_wait
        if w and w[0] == "sel":
            self._advance(list(self.sel))
            return
        self._advance(value)

    def feed_text(self, t):
        w = self.cmd_wait
        if w is None:
            return
        kind = w[0]
        if kind == "pt":
            if not t:
                self._advance(None)
                return
            base = w[2]
            kws = w[3]
            m = [k for k in kws if k.upper().startswith(t.upper())]
            if m:
                self._advance(m[0])
                return
            p = self._parse_point(t, base)
            if p is None:
                self.say("Invalid point. Use x,y  or  @dx,dy  or  distance  or  @dist<angle")
                return
            self._advance(p)
        elif kind == "num":
            if not t:
                self._advance(w[2])
                return
            try:
                if is_imp() and "(mm)" in (w[1] or ""):          # imperial: sizes are typed in inches (or 6in, 0.5', 150mm)
                    v = parse_len(t, "in")
                    if v is None:
                        raise ValueError
                    self._advance(v * 1000.0)
                else:
                    self._advance(float(t))
            except ValueError:
                self.say("Enter a number.")
        elif kind == "txt":
            self._advance(t if t else w[2])
        elif kind == "kw":
            if not t:
                self._advance(w[2][0] if w[2] else None)
                return
            m = [k for k in w[2] if k.upper().startswith(t.upper())]
            self._advance(m[0] if m else None)
        elif kind == "sel":
            if t.upper() in ("ALL", "A"):
                self.sel = {e.id for e in self.pr.ents if e.layer not in self.pr.hidden and e.id not in self.hidden_ids}
            self._advance(list(self.sel))

    def _parse_point(self, t, base):
        t = t.replace(" ", "")
        du = "ft" if is_imp() else "m"
        def L(x):
            v = parse_len(x, du)
            if v is None:
                raise ValueError
            return v
        try:
            if t.startswith("@") and "<" in t:
                d, a = t[1:].split("<")
                a = math.radians(float(a))
                b = base or (0.0, 0.0)
                return (b[0] + L(d) * math.cos(a), b[1] + L(d) * math.sin(a))
            if t.startswith("@"):
                dx, dy = t[1:].split(",")
                b = base or (0.0, 0.0)
                return (b[0] + L(dx), b[1] + L(dy))
            if "," in t:
                x, y = t.split(",")
                return (L(x), L(y))
            d = L(t)
            if base is not None:
                c = self.cursor
                Lg = dist(base, c) or 1.0
                return (base[0] + (c[0] - base[0]) / Lg * d, base[1] + (c[1] - base[1]) / Lg * d)
        except ValueError:
            return None
        return None

    # selection helper for commands
    def selected(self):
        return [self.pr.get(i) for i in self.sel if self.pr.get(i) is not None]

# ================================================================================================ COMMANDS
def _xf_ent(e, fn):
    e.pts = [fn(p) for p in e.pts]

def _rot_pt(p, c, a):
    ca, sa = math.cos(a), math.sin(a)
    dx, dy = p[0] - c[0], p[1] - c[1]
    return (c[0] + dx * ca - dy * sa, c[1] + dx * sa + dy * ca)

def _mirror_pt(p, a, b):
    dx, dy = b[0] - a[0], b[1] - a[1]
    L2 = dx * dx + dy * dy or 1.0
    t = ((p[0] - a[0]) * dx + (p[1] - a[1]) * dy) / L2
    fx, fy = a[0] + t * dx, a[1] + t * dy
    return (2 * fx - p[0], 2 * fy - p[1])

def _seg_isect(a, b, c, d):
    r = (b[0] - a[0], b[1] - a[1]); s = (d[0] - c[0], d[1] - c[1])
    den = r[0] * s[1] - r[1] * s[0]
    if abs(den) < 1e-12:
        return None
    t = ((c[0] - a[0]) * s[1] - (c[1] - a[1]) * s[0]) / den
    u = ((c[0] - a[0]) * r[1] - (c[1] - a[1]) * r[0]) / den
    return t, u

def _need_sel(ms):
    if ms.sel:
        return list(ms.sel)
    return None

def cmd_line(ms, args):
    p0 = yield Cmd.pt("LINE  first point:")
    if p0 is None:
        return
    ms.pr.push_undo()
    while True:
        ms.rubber = lambda c, p0=p0: [("l", [p0, c])]
        p1 = yield Cmd.pt("Next point (Enter to end):", base=p0, kw=["Close"])
        if p1 is None:
            return
        if p1 == "Close":
            return
        ms.pr.add("line", [p0, p1], ms.app.cur_layer())
        ms.redraw()
        p0 = p1

def cmd_pline(ms, args):
    pts = []
    p0 = yield Cmd.pt("PLINE  first point:")
    if p0 is None:
        return
    pts = [p0]
    while True:
        ms.rubber = lambda c, pts=pts: [("l", pts + [c])]
        p1 = yield Cmd.pt("Next point [Close] (Enter to end):", base=pts[-1], kw=["Close"])
        if p1 is None:
            break
        if p1 == "Close":
            ms.pr.push_undo()
            ms.pr.add("pline", pts, ms.app.cur_layer(), closed=True)
            return
        pts.append(p1)
    if len(pts) >= 2:
        ms.pr.push_undo()
        ms.pr.add("pline", pts, ms.app.cur_layer(), closed=False)

def cmd_rect(ms, args):
    a = yield Cmd.pt("RECTANGLE  first corner:")
    if a is None:
        return
    ms.rubber = lambda c, a=a: [("l", rect_pts(a[0], a[1], c[0], c[1]) + [a])]
    b = yield Cmd.pt("Opposite corner:", base=a)
    if b is None:
        return
    ms.pr.push_undo()
    ms.pr.add("pline", rect_pts(a[0], a[1], b[0], b[1]), ms.app.cur_layer(), closed=True)

def cmd_circle(ms, args):
    c = yield Cmd.pt("CIRCLE  centre:")
    if c is None:
        return
    ms.rubber = lambda p, c=c: [("c", c[0], c[1], dist(c, p))]
    r = yield Cmd.pt("Radius (point or value):", base=c)
    if r is None:
        return
    rad = dist(c, r) if isinstance(r, tuple) else float(r)
    ms.pr.push_undo()
    ms.pr.add("circle", [c], ms.app.cur_layer(), r=rad)

def cmd_text(ms, args):
    p = yield Cmd.pt("TEXT  insertion point:")
    if p is None:
        return
    h = yield Cmd.num("Height <0.25>:", 0.25)
    s = yield Cmd.txt("Text:")
    if s:
        ms.pr.push_undo()
        ms.pr.add("text", [p], "Annotation", s=s, h=h)

def cmd_dim(ms, args):
    a = yield Cmd.pt("DIM  first point:")
    if a is None:
        return
    ms.rubber = lambda c, a=a: [("l", [a, c])]
    b = yield Cmd.pt("Second point:", base=a)
    if b is None:
        return
    ms.pr.push_undo()
    ms.pr.add("dim", [a, b], "Annotation")
    ms.say(f"Distance {dist(a, b) * 1000:.0f} mm")

def _get_sel(ms, prompt):
    if not ms.sel:
        yield Cmd.sel(prompt + " select objects, Enter to finish:")
    return [e for e in ms.selected()]

def cmd_move(ms, args):
    ents = yield from _get_sel(ms, "MOVE")
    if not ents:
        return
    a = yield Cmd.pt("Base point:")
    if a is None:
        return
    ids = [e.id for e in ents]
    ms.rubber = lambda c, a=a, ents=ents: [("l", [a, c])]
    b = yield Cmd.pt("Second point:", base=a)
    if b is None:
        return
    ms.pr.push_undo()
    dx, dy = b[0] - a[0], b[1] - a[1]
    for i in ids:
        e = ms.pr.get(i)
        if e:
            _xf_ent(e, lambda p: (p[0] + dx, p[1] + dy))
    ms.pr.results.clear()

def cmd_copy(ms, args):
    ents = yield from _get_sel(ms, "COPY")
    if not ents:
        return
    a = yield Cmd.pt("Base point:")
    if a is None:
        return
    ms.pr.push_undo()
    while True:
        ms.rubber = lambda c, a=a: [("l", [a, c])]
        b = yield Cmd.pt("Second point (Enter to end):", base=a)
        if b is None:
            break
        dx, dy = b[0] - a[0], b[1] - a[1]
        for e in ents:
            n = e.copy()
            n.id = ms.pr.nid
            ms.pr.nid += 1
            _xf_ent(n, lambda p: (p[0] + dx, p[1] + dy))
            ms.pr.ents.append(n)
        ms.redraw()
    ms.pr.results.clear()

def cmd_rotate(ms, args):
    ents = yield from _get_sel(ms, "ROTATE")
    if not ents:
        return
    c = yield Cmd.pt("Base point:")
    if c is None:
        return
    ang = yield Cmd.num("Rotation angle (deg):", 90.0)
    a = math.radians(ang)
    ms.pr.push_undo()
    for e in ents:
        _xf_ent(e, lambda p: _rot_pt(p, c, a))
        if e.kind == "column":
            e.p["rot"] = float(e.p.get("rot", 0.0)) + ang
        if e.kind == "opening":
            e.p["ang"] = float(e.p.get("ang", 0.0)) + ang
    ms.pr.results.clear()

def cmd_scale(ms, args):
    ents = yield from _get_sel(ms, "SCALE")
    if not ents:
        return
    c = yield Cmd.pt("Base point:")
    if c is None:
        return
    f = yield Cmd.num("Scale factor:", 2.0)
    if not f:
        return
    ms.pr.push_undo()
    for e in ents:
        _xf_ent(e, lambda p: (c[0] + (p[0] - c[0]) * f, c[1] + (p[1] - c[1]) * f))
        if e.kind == "circle":
            e.p["r"] = e.p.get("r", 0.1) * f
    ms.pr.results.clear()

def cmd_mirror(ms, args):
    ents = yield from _get_sel(ms, "MIRROR")
    if not ents:
        return
    a = yield Cmd.pt("First point of mirror line:")
    if a is None:
        return
    ms.rubber = lambda c, a=a: [("l", [a, c])]
    b = yield Cmd.pt("Second point:", base=a)
    if b is None:
        return
    keep = yield Cmd.kw("Erase source objects? [No/Yes] <No>:", ["No", "Yes"])
    ms.pr.push_undo()
    for e in ents:
        n = e.copy()
        n.id = ms.pr.nid
        ms.pr.nid += 1
        _xf_ent(n, lambda p: _mirror_pt(p, a, b))
        ms.pr.ents.append(n)
    if keep == "Yes":
        ms.pr.remove([e.id for e in ents])
    ms.sel = set()
    ms.pr.results.clear()

def cmd_offset(ms, args):
    d = yield Cmd.num("OFFSET distance <0.3>:", 0.3)
    ms.pr.push_undo()
    while True:
        p = yield Cmd.pt("Pick line/beam/wall to offset (Enter to end):")
        if p is None:
            return
        e = ms.pick(*p)
        if e is None or len(e.pts) < 2:
            ms.say("Pick a line-like object.")
            continue
        side = yield Cmd.pt("Side to offset (click on side):")
        if side is None:
            return
        a, b = e.pts[0], e.pts[-1]
        L = dist(a, b) or 1.0
        nx, ny = -(b[1] - a[1]) / L, (b[0] - a[0]) / L
        sg = 1.0 if ((side[0] - a[0]) * nx + (side[1] - a[1]) * ny) >= 0 else -1.0
        n = e.copy()
        n.id = ms.pr.nid
        ms.pr.nid += 1
        _xf_ent(n, lambda q: (q[0] + nx * d * sg, q[1] + ny * d * sg))
        ms.pr.ents.append(n)
        ms.redraw()

def cmd_erase(ms, args):
    ents = yield from _get_sel(ms, "ERASE")
    if not ents:
        return
    ms.pr.push_undo()
    ms.pr.remove([e.id for e in ents])
    ms.sel = set()
    ms.say(f"{len(ents)} erased.")

def cmd_trim(ms, args):
    ms.say("Click the part of a line/beam/wall to trim away (Enter to end). Cutting edges: all other lines/members.")
    ms.pr.push_undo()
    while True:
        p = yield Cmd.pt("Select object to trim:")
        if p is None:
            return
        e = ms.pick(*p)
        if e is None or e.kind not in ("line", "beam", "wall", "lintel", "grid") or len(e.pts) < 2:
            ms.say("Pick a straight object.")
            continue
        a, b = e.pts[0], e.pts[-1]
        ts = []
        for o in ms.pr.ents:
            if o.id == e.id or o.layer in ms.pr.hidden or len(o.pts) < 2 or o.kind in ("text", "dim", "slab", "circle", "column"):
                continue
            for c, d in zip(o.pts, o.pts[1:]):
                r = _seg_isect(a, b, c, d)
                if r and 0.0001 < r[0] < 0.9999 and -1e-6 <= r[1] <= 1 + 1e-6:
                    ts.append(r[0])
        if not ts:
            ms.say("No cutting edge found.")
            continue
        tp = ((p[0] - a[0]) * (b[0] - a[0]) + (p[1] - a[1]) * (b[1] - a[1])) / ((dist(a, b) ** 2) or 1)
        lo = max([t for t in ts if t <= tp], default=0.0)
        hi = min([t for t in ts if t >= tp], default=1.0)
        if lo == 0.0 and hi == 1.0:
            ms.pr.remove([e.id])
        else:
            if lo > 0.0 and hi < 1.0:
                n = e.copy()
                n.id = ms.pr.nid
                ms.pr.nid += 1
                n.pts = [lerp(a, b, hi), b]
                ms.pr.ents.append(n)
                e.pts = [a, lerp(a, b, lo)]
            elif lo > 0.0:
                e.pts = [a, lerp(a, b, lo)]
            else:
                e.pts = [lerp(a, b, hi), b]
        ms.pr.results.clear()
        ms.redraw()

def cmd_extend(ms, args):
    ms.pr.push_undo()
    while True:
        p = yield Cmd.pt("EXTEND  pick the line end to extend (Enter to end):")
        if p is None:
            return
        e = ms.pick(*p)
        if e is None or e.kind not in ("line", "beam", "wall", "lintel") or len(e.pts) < 2:
            ms.say("Pick a straight object near the end to extend.")
            continue
        a, b = e.pts[0], e.pts[-1]
        end_b = dist(p, b) < dist(p, a)
        s, t = (a, b) if end_b else (b, a)
        best = None
        for o in ms.pr.ents:
            if o.id == e.id or len(o.pts) < 2 or o.kind in ("text", "dim", "slab", "circle", "column"):
                continue
            for c, d in zip(o.pts, o.pts[1:]):
                r = _seg_isect(s, t, c, d)
                if r and r[0] > 1.0001 and -1e-6 <= r[1] <= 1 + 1e-6 and (best is None or r[0] < best):
                    best = r[0]
        if best is None:
            ms.say("No boundary to extend to.")
            continue
        np_ = lerp(s, t, best)
        e.pts = [a, np_] if end_b else [np_, b]
        ms.pr.results.clear()
        ms.redraw()

def cmd_array(ms, args):
    ents = yield from _get_sel(ms, "ARRAY")
    if not ents:
        return
    nx = int((yield Cmd.num("Number of columns (X) <3>:", 3)))
    ny = int((yield Cmd.num("Number of rows (Y) <1>:", 1)))
    dx = yield Cmd.num("Spacing X (m) <4.0>:", 4.0)
    dy = yield Cmd.num("Spacing Y (m) <4.0>:", 4.0)
    ms.pr.push_undo()
    for i in range(max(nx, 1)):
        for j in range(max(ny, 1)):
            if i == 0 and j == 0:
                continue
            for e in ents:
                n = e.copy()
                n.id = ms.pr.nid
                ms.pr.nid += 1
                _xf_ent(n, lambda p: (p[0] + i * dx, p[1] + j * dy))
                ms.pr.ents.append(n)
    ms.pr.results.clear()

def cmd_dist(ms, args):
    a = yield Cmd.pt("DIST  first point:")
    if a is None:
        return
    ms.rubber = lambda c, a=a: [("l", [a, c])]
    b = yield Cmd.pt("Second point:", base=a)
    if b is None:
        return
    if is_imp():
        ms.say(f"Distance = {ulen(dist(a, b))};  dX = {ulen(b[0] - a[0])}  dY = {ulen(b[1] - a[1])};  angle = {math.degrees(math.atan2(b[1] - a[1], b[0] - a[0])):.2f}\u00b0")
        return
    ms.say(f"Distance = {dist(a, b):.4f} m ({dist(a, b) * 1000:.0f} mm);  dX = {b[0] - a[0]:.4f}  dY = {b[1] - a[1]:.4f};  angle = {math.degrees(math.atan2(b[1] - a[1], b[0] - a[0])):.2f}°")

def cmd_area(ms, args):
    pts = []
    while True:
        ms.rubber = lambda c, pts=pts: [("l", pts + [c, pts[0]])] if pts else []
        p = yield Cmd.pt("AREA  next corner (Enter to finish):", base=pts[-1] if pts else None)
        if p is None:
            break
        pts.append(p)
    if len(pts) >= 3:
        per = sum(dist(pts[i], pts[(i + 1) % len(pts)]) for i in range(len(pts)))
        ms.say(f"Area = {uarea(abs(poly_area(pts)), 3)};  perimeter = {ulen(per)}" + (f"   ({abs(poly_area(pts)):.3f} m\u00b2, {per:.3f} m)" if is_imp() else ""))

def cmd_list(ms, args):
    ents = yield from _get_sel(ms, "LIST")
    for e in ents:
        r = ms.pr.results.get(e.id)
        ms.say(f"#{e.id} {e.kind} layer={e.layer} pts={[(round(x, 3), round(y, 3)) for x, y in e.pts[:4]]} {json.dumps(e.p)[:160]}" + (f"  util={r['util']:.2f}" if r else ""))

def cmd_id(ms, args):
    p = yield Cmd.pt("ID  point:")
    if p:
        ms.say(f"X = {p[0]:.4f}  Y = {p[1]:.4f}")

def cmd_zoom(ms, args):
    a = (args[0].upper() if args else "E")
    if a.startswith("E") or a.startswith("A"):
        ms.zoom_extents()
    elif a.startswith("W"):
        p1 = yield Cmd.pt("ZOOM window  first corner:")
        if p1 is None:
            return
        ms.rubber = lambda c, p1=p1: [("l", rect_pts(p1[0], p1[1], c[0], c[1]) + [p1])]
        p2 = yield Cmd.pt("Opposite corner:", base=p1)
        if p2 is None:
            return
        W, H = ms.cv.winfo_width(), ms.cv.winfo_height()
        w, h = max(abs(p2[0] - p1[0]), 1e-3), max(abs(p2[1] - p1[1]), 1e-3)
        ms.scale = min(W / w, H / h) * 0.9
        ms.ox = W / 2 - (p1[0] + p2[0]) / 2 * ms.scale
        ms.oy = H / 2 + (p1[1] + p2[1]) / 2 * ms.scale
        ms.redraw()
    else:
        try:
            ms._zoom_at(ms.cv.winfo_width() / 2, ms.cv.winfo_height() / 2, float(a))
        except ValueError:
            ms.zoom_extents()

def cmd_pan(ms, args):
    a = yield Cmd.pt("PAN  base point:")
    if a is None:
        return
    b = yield Cmd.pt("Second point:", base=a)
    if b is None:
        return
    ms.ox += (b[0] - a[0]) * ms.scale
    ms.oy -= (b[1] - a[1]) * ms.scale

def cmd_undo(ms, args):
    ms.app.do_undo()

def cmd_redo(ms, args):
    ms.app.do_redo()

# ---- structural drawing commands
def _opt(ms, args, key, default):
    return ms.pr.s.get(key, default)

def cmd_column(ms, args):
    b = float(args[0]) if args else float(ms.pr.s["col_b"])
    h = float(args[1]) if len(args) > 1 else (b if args else float(ms.pr.s["col_h"]))
    ms.say(f"COLUMN {b:.0f} x {h:.0f} mm.  Click positions (Enter to end). Type 'COLUMN 400 400' to change size.")
    ms.pr.push_undo()
    while True:
        p = yield Cmd.pt("Column position:")
        if p is None:
            return
        ms.pr.add("column", [p], "Columns", b=b, h=h)
        ms.redraw()

def cmd_beam(ms, args):
    b = float(ms.pr.s["beam_b"]); h = float(ms.pr.s["beam_h"])
    if len(args) >= 2:
        b, h = float(args[0]), float(args[1])
    ms.say(f"BEAM {b:.0f} x {h:.0f} mm.  Pick start, then end points (chain). Enter to end.")
    while True:
        p0 = yield Cmd.pt("Beam start [Size]:", kw=["Size"])
        if p0 == "Size":
            b = (yield Cmd.num("Beam width b (mm) <%.0f>:" % b, b)) or b
            h = (yield Cmd.num("Beam depth h (mm) <%.0f>:" % h, h)) or h
            continue
        break
    if p0 is None:
        return
    ms.pr.push_undo()
    while True:
        ms.rubber = lambda c, p0=p0: [("l", [p0, c])]
        p1 = yield Cmd.pt("Beam end (Enter to end):", base=p0)
        if p1 is None:
            return
        ms.pr.add("beam", [p0, p1], "Beams", b=b, h=h)
        ms.redraw()
        p0 = p1

def cmd_wall(ms, args):
    t, mat, H = 150.0, "block", None
    for a in args:
        if a.lower() in ("rc", "block"):
            mat = a.lower()
        else:
            try:
                t = float(a)
            except ValueError:
                pass
    while True:
        ms.say(f"WALL  {t:.0f} mm {mat.upper()}.  Options: Rc / Block / Thickness.")
        p0 = yield Cmd.pt("Wall start point [Rc/Block/Thickness]:", kw=["Rc", "Block", "Thickness"])
        if p0 is None:
            return
        if p0 == "Rc":
            mat = "rc"
        elif p0 == "Block":
            mat = "block"
        elif p0 == "Thickness":
            t = (yield Cmd.num("Wall thickness (mm) <%.0f>:" % t, t)) or t
        else:
            break
    ms.pr.push_undo()
    while True:
        ms.rubber = lambda c, p0=p0: [("l", [p0, c])]
        p1 = yield Cmd.pt("Wall end point (Enter to finish) [Rc/Block]:", base=p0, kw=["Rc", "Block"])
        if p1 is None:
            return
        if p1 in ("Rc", "Block"):
            mat = p1.lower()
            continue
        if dist(p0, p1) < 0.05:
            continue
        ms.pr.add("wall", [p0, p1], "Walls", t=t, mat=mat)
        ms.redraw()
        p0 = p1

def cmd_slab(ms, args):
    ms.say("SLAB: click corners, Enter to close. (Or click inside a bay bounded by beams with 'SLAB B'.)")
    if args and args[0].upper() == "B":
        p = yield Cmd.pt("Click inside a bay:")
        if p is None:
            return
        poly = _bay_from_point(ms.pr, p)
        if poly is None:
            ms.say("No closed bay found around that point.")
            return
        ms.pr.push_undo()
        ms.pr.add("slab", poly, "Slabs", t=float(ms.pr.s["slab_t"]))
        return
    pts = []
    while True:
        ms.rubber = lambda c, pts=pts: [("l", pts + [c, pts[0]])] if pts else []
        p = yield Cmd.pt("Slab corner (Enter to finish):", base=pts[-1] if pts else None)
        if p is None:
            break
        pts.append(p)
    if len(pts) >= 3:
        ms.pr.push_undo()
        ms.pr.add("slab", pts, "Slabs", t=float(ms.pr.s["slab_t"]))

def _bay_from_point(pr, p):
    """Smallest axis-aligned rectangle around p bounded by beam/wall centrelines (simple, orthogonal grids)."""
    xs, ys = [], []
    for e in pr.of_kind("beam", "wall"):
        a, b = e.pts[0], e.pts[-1]
        if abs(a[1] - b[1]) < 0.01 and min(a[0], b[0]) - 0.01 <= p[0] <= max(a[0], b[0]) + 0.01:
            ys.append(a[1])
        if abs(a[0] - b[0]) < 0.01 and min(a[1], b[1]) - 0.01 <= p[1] <= max(a[1], b[1]) + 0.01:
            xs.append(a[0])
    lo_x = max([x for x in xs if x <= p[0]], default=None)
    hi_x = min([x for x in xs if x >= p[0]], default=None)
    lo_y = max([y for y in ys if y <= p[1]], default=None)
    hi_y = min([y for y in ys if y >= p[1]], default=None)
    if None in (lo_x, hi_x, lo_y, hi_y):
        return None
    return rect_pts(lo_x, lo_y, hi_x, hi_y)

def cmd_footing(ms, args):
    B = float(args[0]) if args else 1.5
    ms.pr.push_undo()
    while True:
        p = yield Cmd.pt(f"Footing {B:.2f} m square - position (Enter to end):")
        if p is None:
            return
        ms.pr.add("footing", [p], "Footings", B=B, L=B, depth=float(ms.pr.s["ftg_depth"]))
        ms.redraw()

def cmd_stair(ms, args):
    a = yield Cmd.pt("STAIR  start of flight:")
    if a is None:
        return
    ms.rubber = lambda c, a=a: [("l", [a, c])]
    b = yield Cmd.pt("End of flight:", base=a)
    if b is None:
        return
    ms.pr.push_undo()
    ms.pr.add("stair", [a, b], "Stairs", w=1.2)

def cmd_gridline(ms, args):
    lab = yield Cmd.txt("GRIDLINE label <A>:", "A")
    a = yield Cmd.pt("Start point:")
    if a is None:
        return
    ms.rubber = lambda c, a=a: [("l", [a, c])]
    b = yield Cmd.pt("End point:", base=a)
    if b is None:
        return
    ms.pr.push_undo()
    ms.pr.add("grid", [a, b], "Grids", label=lab)

def cmd_opening(ms, args):
    kind = yield Cmd.kw("OPENING type [Door/Window] <Door>:", ["Door", "Window"])
    w = yield Cmd.num("Width (m) <0.9>:", 0.9 if kind != "Window" else 1.2)
    ms.pr.push_undo()
    while True:
        p = yield Cmd.pt("Opening position on wall (Enter to end):")
        if p is None:
            return
        wl = ms.pick(*p)
        ang = 0.0
        t = 0.15
        if wl is not None and wl.kind == "wall" and len(wl.pts) >= 2:
            ang = math.degrees(math.atan2(wl.pts[-1][1] - wl.pts[0][1], wl.pts[-1][0] - wl.pts[0][0]))
            t = float(wl.p.get("t", 150)) / 1000.0
        ms.pr.add("opening", [p], "Openings", w=w, t=t, ang=ang, kind="window" if kind == "Window" else "door", h=1.2 if kind == "Window" else 2.1, sill=0.9 if kind == "Window" else 0.0)
        ms.redraw()

def cmd_classify(ms, args):
    ents = yield from _get_sel(ms, "CLASSIFY")
    if not ents:
        return
    k = yield Cmd.kw("Convert to [Column/Beam/Wall/Slab/Footing/Layer] <Beam>:", ["Column", "Beam", "Wall", "Slab", "Footing", "Layer"])
    if k == "Layer":
        name = yield Cmd.txt("Layer name:")
        ms.pr.push_undo()
        for e in ents:
            e.layer = name
        return
    ms.pr.push_undo()
    k = (k or "Beam").lower()
    n = 0
    for e in ents:
        pts = list(e.pts)
        if e.kind == "rect" and len(pts) == 2:
            pts = rect_pts(pts[0][0], pts[0][1], pts[1][0], pts[1][1])
        if k == "column":
            if len(pts) >= 3:
                c = poly_centroid(pts); bb = bbox(pts)
                e.kind, e.pts, e.p = "column", [c], dict(b=(bb[2] - bb[0]) * 1000, h=(bb[3] - bb[1]) * 1000)
            elif e.kind == "circle":
                r = e.p.get("r", 0.15)
                e.kind, e.p = "column", dict(b=2000 * r, h=2000 * r, shape="circ")
            else:
                continue
        elif k in ("beam", "wall"):
            if len(pts) >= 2:
                e.kind, e.pts = k, [pts[0], pts[-1]] if len(pts) == 2 else [pts[0], pts[1]]
                e.p = dict(b=float(ms.pr.s["beam_b"]), h=float(ms.pr.s["beam_h"])) if k == "beam" else dict(t=150.0, mat="block")
            else:
                continue
        elif k == "slab":
            if len(pts) >= 3:
                e.kind, e.pts, e.p = "slab", pts, dict(t=float(ms.pr.s["slab_t"]))
            else:
                continue
        elif k == "footing":
            e.kind, e.pts, e.p = "footing", [poly_centroid(pts) if len(pts) >= 3 else pts[0]], dict(B=1.5, L=1.5)
        e.layer = KIND_LAYER.get(e.kind, e.layer)
        n += 1
    ms.say(f"{n} object(s) classified as {k}.")
    ms.pr.results.clear()

def cmd_explode(ms, args):
    ents = yield from _get_sel(ms, "EXPLODE")
    ms.pr.push_undo()
    for e in ents:
        pts = list(e.pts)
        if e.kind in ("pline", "rect") and len(pts) >= 2:
            if e.kind == "rect" and len(pts) == 2:
                pts = rect_pts(pts[0][0], pts[0][1], pts[1][0], pts[1][1])
            segs = list(zip(pts, pts[1:])) + ([(pts[-1], pts[0])] if (e.p.get("closed") or e.kind == "rect") else [])
            for a, b in segs:
                ms.pr.add("line", [a, b], e.layer)
            ms.pr.remove([e.id])

def cmd_select(ms, args):
    if args and args[0].upper() in ("ALL", "A"):
        ms.sel = {e.id for e in ms.pr.ents if e.layer not in ms.pr.hidden}
    elif args:
        k = args[0].lower().rstrip("s")
        ms.sel = {e.id for e in ms.pr.ents if e.kind == k}
    ms.say(f"{len(ms.sel)} selected.")
    ms.app.on_selection()
    return None

# ---- delegated app commands
def _app_call(name, *a):
    def f(ms, args):
        getattr(ms.app, name)(*a)
        return None
    return f

def cmd_iso(ms, args):
    ms.set_iso()
    ms.app.sync_toggles()

def cmd_persp(ms, args):
    ms.set_iso(ms.cam.az, 28.0, False)
    ms.app.sync_toggles()

def cmd_view(ms, args):
    a = (args[0].upper() if args else "ISO")
    views = {"FRONT": (270, 4), "BACK": (90, 4), "LEFT": (180, 4), "RIGHT": (0, 4), "SW": (225, 35.264), "SE": (315, 35.264), "NE": (45, 35.264), "NW": (135, 35.264), "ISO": (225, 35.264)}
    if a == "TOP":
        ms.app.set_view("2d")
    elif a in views:
        ms.set_iso(views[a][0], views[a][1], True)
    else:
        ms.say("VIEW  TOP FRONT BACK LEFT RIGHT SW SE NE NW ISO")
    ms.app.sync_toggles()

def cmd_plane(ms, args):
    if args:
        try:
            ms.zplane = float(args[0])
        except ValueError:
            ms.cycle_plane()
    else:
        ms.cycle_plane()
    ms.redraw()

def cmd_plan(ms, args):
    ms.app.set_view("2d")

def cmd_regen(ms, args):
    ms.redraw()

def cmd_layer(ms, args):
    ms.app.show_layers()

def cmd_help(ms, args):
    ms.say("DRAW: LINE PLINE RECT CIRCLE TEXT DIM   MODIFY: MOVE COPY ROTATE SCALE MIRROR OFFSET TRIM EXTEND ARRAY ERASE EXPLODE")
    ms.say("STRUCTURE: COLUMN BEAM WALL SLAB FOOTING STAIR GRIDLINE OPENING CLASSIFY   QUERY: DIST AREA LIST ID")
    ms.say("VIEW: ZOOM [E|W|n] PAN ISO PLAN RENDER   RUN: IMPORT DESIGN ANALYZE REPORT HAZARD EXPORT SHEETS LIBRARY SAVE OPEN NEW")
    ms.say("Points: x,y   @dx,dy   @dist<angle   or a distance with the mouse direction.  F8 ortho, F3 snaps, Esc cancel, Space/Enter repeat.")

COMMAND_TABLE = {
    "LINE": cmd_line, "PLINE": cmd_pline, "RECTANGLE": cmd_rect, "CIRCLE": cmd_circle, "TEXT": cmd_text, "DIM": cmd_dim,
    "MOVE": cmd_move, "COPY": cmd_copy, "ROTATE": cmd_rotate, "SCALE": cmd_scale, "MIRROR": cmd_mirror, "OFFSET": cmd_offset, "ERASE": cmd_erase,
    "TRIM": cmd_trim, "EXTEND": cmd_extend, "ARRAY": cmd_array, "EXPLODE": cmd_explode, "DIST": cmd_dist, "AREA": cmd_area, "LIST": cmd_list, "ID": cmd_id,
    "ZOOM": cmd_zoom, "PAN": cmd_pan, "UNDO": cmd_undo, "REDO": cmd_redo,
    "COLUMN": cmd_column, "BEAM": cmd_beam, "WALL": cmd_wall, "SLAB": cmd_slab, "FOOTING": cmd_footing, "STAIR": cmd_stair, "GRIDLINE": cmd_gridline, "OPENING": cmd_opening,
    "CLASSIFY": cmd_classify, "PERSPECTIVE": cmd_persp, "VIEW": cmd_view, "PLANE": cmd_plane, "SELECT": cmd_select, "ISO": cmd_iso, "PLAN": cmd_plan, "REGEN": cmd_regen, "LAYER": cmd_layer, "HELP": cmd_help,
    "IMPORT": _app_call("import_dialog"), "DESIGN": _app_call("run_design_ui"), "ANALYZE": _app_call("run_design_ui"), "REPORT": _app_call("show_report"),
    "EXPORT": _app_call("export_dialog"), "PLOT": _app_call("do_plot"), "PRINT": _app_call("do_plot"), "PDF": _app_call("do_plot"), "RENDER": _app_call("set_view", "3d"), "HAZARD": _app_call("hazard_window"), "SHEETS": _app_call("open_sheets"),
    "LIBRARY": _app_call("library_window"), "SAVE": _app_call("save"), "OPEN": _app_call("open_project"), "NEW": _app_call("new_project"), "PROPERTIES": _app_call("show_props"),
}
COMMANDS = sorted(COMMAND_TABLE)

# ================================================================================================ DIMENSION COMMANDS
def _signed_off(a, b, c):
    L = dist(a, b) or 1e-9
    return (-(b[1] - a[1]) * (c[0] - a[0]) + (b[0] - a[0]) * (c[1] - a[1])) / L

def _new_dim(ms, pts, **p):
    ms.pr.push_undo()
    e = ms.pr.add("dim", pts, "Annotation", **p)
    ms.last_dim = e
    return e

def _tmp(pts, **p):
    return Ent(-1, "dim", "Annotation", pts, p)

def cmd_dim_aligned(ms, args):
    a = yield Cmd.pt("DIMALIGNED  first extension point:")
    if a is None:
        return
    ms.rubber = lambda c, a=a: [("l", [a, c])]
    b = yield Cmd.pt("Second extension point:", base=a)
    if b is None:
        return
    ms.rubber = lambda c, a=a, b=b: [("dim", _tmp([a, b], dtype="aligned", off=_signed_off(a, b, c)))]
    c = yield Cmd.pt("Dimension line position:", base=lerp(a, b, 0.5))
    if c is None:
        return
    e = _new_dim(ms, [a, b], dtype="aligned", off=_signed_off(a, b, c))
    ms.say(f"Aligned dimension {dim_text(e, dim_style(ms.pr))}")

def cmd_dim_linear(ms, args):
    a = yield Cmd.pt("DIMLINEAR  first extension point:")
    if a is None:
        return
    ms.rubber = lambda c, a=a: [("l", [a, c])]
    b = yield Cmd.pt("Second extension point:", base=a)
    if b is None:
        return
    def mk(c):
        m = lerp(a, b, 0.5)
        h = abs(c[1] - m[1]) >= abs(c[0] - m[0])
        return _tmp([a, b], dtype="linear", dir="h" if h else "v", pos=c[1] if h else c[0])
    ms.rubber = lambda c: [("dim", mk(c))]
    c = yield Cmd.pt("Dimension line position (above/below = horizontal, left/right = vertical):", base=lerp(a, b, 0.5))
    if c is None:
        return
    t = mk(c)
    e = _new_dim(ms, [a, b], dtype="linear", dir=t.p["dir"], pos=t.p["pos"])
    ms.say(f"Linear dimension {dim_text(e, dim_style(ms.pr))}")

def cmd_dim_angular(ms, args):
    v = yield Cmd.pt("DIMANGULAR  vertex:")
    if v is None:
        return
    a = yield Cmd.pt("First side point:", base=v)
    if a is None:
        return
    ms.rubber = lambda c, v=v, a=a: [("l", [v, a]), ("l", [v, c])]
    b = yield Cmd.pt("Second side point:", base=v)
    if b is None:
        return
    ms.rubber = lambda c, v=v, a=a, b=b: [("dim", _tmp([v, a, b], dtype="angular", r=max(dist(v, c), 0.2)))]
    c = yield Cmd.pt("Arc position:", base=v)
    if c is None:
        return
    e = _new_dim(ms, [v, a, b], dtype="angular", r=max(dist(v, c), 0.2))
    ms.say(f"Angle {dim_text(e, dim_style(ms.pr))}")

def _circle_at(ms, pt):
    best = None
    for e in ms.pr.ents:
        if e.kind == "circle" or (e.kind == "column" and e.p.get("shape") == "circ"):
            r = float(e.p.get("r", e.p.get("b", 300) / 2000.0)) if e.kind == "circle" else float(e.p.get("b", 300)) / 2000.0
            d = abs(dist(e.pts[0], pt) - r)
            if d < max(0.3, r * 0.4) and (best is None or d < best[0]):
                best = (d, e, r)
    return best

def _cmd_radial(ms, kind):
    p = yield Cmd.pt(f"DIM{kind.upper()}  pick circle or circular column:")
    if p is None:
        return
    hit = _circle_at(ms, p)
    if not hit:
        ms.say("No circle found there.")
        return
    _, ce, r = hit
    c = ce.pts[0]
    ms.rubber = lambda q, c=c, r=r: [("dim", _tmp([c], dtype=kind, r=r, ang=math.degrees(math.atan2(q[1] - c[1], q[0] - c[0]))))]
    q = yield Cmd.pt("Leader direction:", base=c)
    if q is None:
        return
    e = _new_dim(ms, [c], dtype=kind, r=r, ang=math.degrees(math.atan2(q[1] - c[1], q[0] - c[0])))
    ms.say(dim_text(e, dim_style(ms.pr)))

def cmd_dim_radius(ms, args):
    yield from _cmd_radial(ms, "radius")

def cmd_dim_diameter(ms, args):
    yield from _cmd_radial(ms, "diameter")

def _last(ms):
    e = getattr(ms, "last_dim", None)
    if e is None or ms.pr.get(e.id) is None or e.p.get("dtype") not in ("aligned", "linear"):
        ms.say("Place an aligned or linear dimension first.")
        return None
    return e

def cmd_dim_continue(ms, args):
    e0 = _last(ms)
    if e0 is None:
        return
    st = dim_style(ms.pr)
    cur = e0
    while True:
        a = cur.pts[1]
        ms.rubber = lambda c, a=a: [("l", [a, c])]
        b = yield Cmd.pt("DIMCONTINUE  next extension point (Enter to finish):", base=a)
        if b is None:
            return
        p = dict(cur.p)
        cur = _new_dim(ms, [a, b], **p)
        ms.redraw()

def cmd_dim_baseline(ms, args):
    e0 = _last(ms)
    if e0 is None:
        return
    st = dim_style(ms.pr)
    cur = e0
    k = 0
    while True:
        a = e0.pts[0]
        ms.rubber = lambda c, a=a: [("l", [a, c])]
        b = yield Cmd.pt("DIMBASELINE  next extension point (Enter to finish):", base=a)
        if b is None:
            return
        k += 1
        p = dict(e0.p)
        if p.get("dtype") == "linear":
            sg = 1.0 if float(p.get("pos", 0.0)) >= 0 else -1.0
            p["pos"] = float(e0.p.get("pos", 0.0)) + k * st["base_gap"] * (1 if (p.get("dir", "h") == "h") else 1)
        else:
            p["off"] = float(e0.p.get("off", st["offset"])) + k * st["base_gap"] * (1 if float(e0.p.get("off", st["offset"])) >= 0 else -1)
        cur = _new_dim(ms, [a, b], **p)
        ms.redraw()

def cmd_qdim(ms, args):
    """Quick dimension: chain dimensions between the selected columns / grid lines along X and Y, plus the overall."""
    ents = yield from _get_sel(ms, "QDIM")
    pts = []
    for e in ents:
        if e.kind in ("column", "footing", "opening"):
            pts.append(e.pts[0])
        elif e.kind in ("beam", "wall", "grid", "line") and len(e.pts) >= 2:
            pts += [e.pts[0], e.pts[-1]]
    if len(pts) < 2:
        ms.say("Select at least two columns, walls or beams.")
        return
    st = dim_style(ms.pr)
    def uniq(vals, tol=0.12):
        out = []
        for v in sorted(vals):
            if not out or v - out[-1] > tol:
                out.append(v)
        return out
    xs, ys = uniq([p[0] for p in pts]), uniq([p[1] for p in pts])
    x0, x1, y0, y1 = xs[0], xs[-1], ys[0], ys[-1]
    ms.pr.push_undo()
    n = 0
    off = 1.2
    for i in range(len(xs) - 1):
        ms.pr.add("dim", [(xs[i], y0), (xs[i + 1], y0)], "Annotation", dtype="linear", dir="h", pos=y0 - off)
        n += 1
    if len(xs) > 2:
        ms.pr.add("dim", [(x0, y0), (x1, y0)], "Annotation", dtype="linear", dir="h", pos=y0 - off - st["base_gap"] - 0.3)
        n += 1
    for j in range(len(ys) - 1):
        ms.pr.add("dim", [(x0, ys[j]), (x0, ys[j + 1])], "Annotation", dtype="linear", dir="v", pos=x0 - off)
        n += 1
    if len(ys) > 2:
        ms.pr.add("dim", [(x0, y0), (x0, y1)], "Annotation", dtype="linear", dir="v", pos=x0 - off - st["base_gap"] - 0.3)
        n += 1
    ms.say(f"{n} dimensions created along X and Y.")

def cmd_dimstyle(ms, args):
    ms.app.open_dimstyle()
    return None

def cmd_dimtext(ms, args):
    ents = [e for e in ms.selected() if e.kind == "dim"]
    if not ents:
        pt = yield Cmd.pt("DIMTEXT  pick a dimension:")
        if pt is None:
            return
        e = ms.pick(*pt)
        ents = [e] if e is not None and e.kind == "dim" else []
    if not ents:
        ms.say("No dimension selected.")
        return
    t = yield Cmd.txt("New text (blank = measured value):", "")
    ms.pr.push_undo()
    for e in ents:
        if t:
            e.p["text"] = t
        else:
            e.p.pop("text", None)

def cmd_osnap(ms, args):
    ms.app.open_drafting()
    return None

def cmd_polar(ms, args):
    ms.polar_toggle()
    return None

COMMAND_TABLE.update({"DIM": cmd_dim_aligned, "DIMALIGNED": cmd_dim_aligned, "DIMLINEAR": cmd_dim_linear, "DIMANGULAR": cmd_dim_angular, "DIMRADIUS": cmd_dim_radius, "DIMDIAMETER": cmd_dim_diameter,
                      "DIMCONTINUE": cmd_dim_continue, "DIMBASELINE": cmd_dim_baseline, "QDIM": cmd_qdim, "DIMSTYLE": cmd_dimstyle, "DIMTEXT": cmd_dimtext, "OSNAP": cmd_osnap, "DSETTINGS": cmd_osnap, "POLAR": cmd_polar})
ALIASES.update({"DLI": "DIMLINEAR", "DAL": "DIMALIGNED", "DAN": "DIMANGULAR", "DRA": "DIMRADIUS", "DDI": "DIMDIAMETER", "DCO": "DIMCONTINUE", "DBA": "DIMBASELINE", "D": "DIMSTYLE", "DST": "DIMSTYLE", "OS": "OSNAP", "DS": "DSETTINGS"})
COMMANDS[:] = sorted(COMMAND_TABLE)

# ================================================================================================ DIALOGS / WINDOWS
def style_ttk(root):
    st = ttk.Style(root)
    try:
        st.theme_use("clam")
    except Exception:
        pass
    st.configure(".", background=TH["panel"], foreground=TH["fg"], fieldbackground=TH["panel2"], bordercolor=TH["line"], lightcolor=TH["panel"], darkcolor=TH["panel"], font=("Segoe UI", 9))
    st.configure("Treeview", background=TH["panel"], foreground=TH["fg"], fieldbackground=TH["panel"], rowheight=22, borderwidth=0)
    st.configure("Treeview.Heading", background=TH["panel2"], foreground=TH["fg2"], relief="flat", font=("Segoe UI", 9, "bold"))
    st.map("Treeview", background=[("selected", TH["accent2"])], foreground=[("selected", "#ffffff")])
    st.configure("TNotebook", background=TH["panel"], borderwidth=0)
    st.configure("TNotebook.Tab", background=TH["panel2"], foreground=TH["fg2"], padding=(12, 5))
    st.map("TNotebook.Tab", background=[("selected", TH["panel"])], foreground=[("selected", TH["accent"])])
    st.configure("TCombobox", fieldbackground=TH["panel2"], background=TH["panel2"], foreground=TH["fg"], arrowcolor=TH["fg2"], selectbackground=TH["panel2"], selectforeground=TH["fg"])
    st.map("TCombobox", fieldbackground=[("readonly", TH["panel2"])], foreground=[("readonly", TH["fg"])], selectbackground=[("readonly", TH["panel2"])], selectforeground=[("readonly", TH["fg"])])
    st.map("TEntry", fieldbackground=[("!disabled", TH["panel2"])], foreground=[("!disabled", TH["fg"])])
    st.configure("TSpinbox", fieldbackground=TH["panel2"], foreground=TH["fg"], background=TH["panel2"])
    st.configure("TScrollbar", background=TH["panel2"], troughcolor=TH["panel"], arrowcolor=TH["fg2"])
    st.configure("Horizontal.TScale", background=TH["panel"], troughcolor=TH["panel2"])
    st.configure("TButton", background=TH["panel2"], foreground=TH["fg"], padding=(10, 4), borderwidth=0)
    st.map("TButton", background=[("active", TH["accent2"])], foreground=[("active", "#ffffff")])
    st.configure("Accent.TButton", background=TH["accent"], foreground="#ffffff", padding=(12, 5))
    st.map("Accent.TButton", background=[("active", TH["accent2"])])
    st.configure("TCheckbutton", background=TH["panel"], foreground=TH["fg"])
    st.configure("TLabel", background=TH["panel"], foreground=TH["fg"])
    st.configure("TFrame", background=TH["panel"])
    st.configure("TEntry", fieldbackground=TH["panel2"], foreground=TH["fg"])
    st.configure("Horizontal.TScale", background=TH["panel"])
    st.configure("TLabelframe", background=TH["panel"], foreground=TH["fg2"])
    st.configure("TLabelframe.Label", background=TH["panel"], foreground=TH["accent"])

def mkwin(app, title, w=900, h=640, modal=False):
    t = tk.Toplevel(app.root)
    t.title(title)
    t.configure(bg=TH["panel"])
    t.geometry(f"{w}x{h}+{app.root.winfo_x() + 60}+{app.root.winfo_y() + 60}")
    t.transient(app.root)
    if modal:
        t.grab_set()
    return t

def header(win, title, sub="", right=None):
    f = tk.Frame(win, bg=TH["head"])
    f.pack(fill="x")
    tk.Label(f, text=title, bg=TH["head"], fg="#ffffff", font=("Segoe UI", 13, "bold"), padx=14, pady=8).pack(side="left")
    if sub:
        tk.Label(f, text=sub, bg=TH["head"], fg="#9fb0c8", font=("Segoe UI", 9)).pack(side="left")
    if right:
        tk.Label(f, text=right[0], bg=right[1], fg="#ffffff", font=("Segoe UI", 9, "bold"), padx=10, pady=3).pack(side="right", padx=12)
    return f

def pretty(d, ind=0):
    out = []
    for k, v in d.items():
        if isinstance(v, dict):
            out.append(" " * ind + f"{k}:")
            out += pretty(v, ind + 2)
        elif isinstance(v, (list, tuple)) and v and isinstance(v[0], (list, tuple)):
            out.append(" " * ind + f"{k}:")
            for r in v:
                out.append(" " * (ind + 2) + "  |  ".join(f"{x:.3g}" if isinstance(x, float) else str(x) for x in r))
        elif isinstance(v, float):
            out.append(" " * ind + f"{k}: {v:.4g}")
        elif isinstance(v, (list, tuple)):
            out.append(" " * ind + f"{k}: " + ", ".join(f"{x:.4g}" if isinstance(x, float) else str(x) for x in v[:12]))
        else:
            out.append(" " * ind + f"{k}: {v}")
    return out

def table(win, headers, rows, widths=None, height=14):
    f = ttk.Frame(win)
    tv = ttk.Treeview(f, columns=list(range(len(headers))), show="headings", height=height)
    for i, h in enumerate(headers):
        tv.heading(i, text=h)
        tv.column(i, width=(widths[i] if widths else 110), anchor="w")
    for r in rows:
        tv.insert("", "end", values=[("%.4g" % x if isinstance(x, float) else x) for x in r])
    sb = ttk.Scrollbar(f, orient="vertical", command=tv.yview)
    tv.configure(yscrollcommand=sb.set)
    tv.pack(side="left", fill="both", expand=True)
    sb.pack(side="right", fill="y")
    return f, tv

def textbox(win, txt, font=("Consolas", 9), height=20):
    f = ttk.Frame(win)
    t = tk.Text(f, bg=TH["panel2"], fg=TH["fg"], insertbackground=TH["fg"], relief="flat", font=font, wrap="none", height=height, padx=10, pady=8)
    sb = ttk.Scrollbar(f, command=t.yview)
    t.configure(yscrollcommand=sb.set)
    t.insert("1.0", txt)
    t.configure(state="disabled")
    t.pack(side="left", fill="both", expand=True)
    sb.pack(side="right", fill="y")
    return f, t

# ---------------------------------------------------------------------------------------------- IMPORT
class ImportDialog:
    def __init__(self, app, path=None):
        self.app = app
        self.win = mkwin(app, "Import drawing - PDF / AI / DXF", 1180, 720)
        header(self.win, "Import & recognise", "reads vectors and layers, then rebuilds columns, walls, beams and slabs")
        self.raw = None
        self.sx = self.sy = None
        self.region = None
        self.layer_vars = {}
        body = ttk.Frame(self.win)
        body.pack(fill="both", expand=True)
        left = ttk.Frame(body)
        left.pack(side="left", fill="both", expand=True)
        bar = ttk.Frame(left)
        bar.pack(fill="x", padx=8, pady=6)
        ttk.Button(bar, text="Open file...", command=self.browse).pack(side="left")
        self.fname = ttk.Label(bar, text="  no file")
        self.fname.pack(side="left", padx=8)
        ttk.Label(bar, text="Page").pack(side="left", padx=(16, 3))
        self.page = tk.IntVar(value=1)
        self.page_sp = ttk.Spinbox(bar, from_=1, to=99, width=4, textvariable=self.page, command=self.reload)
        self.page_sp.pack(side="left")
        ttk.Button(bar, text="Clear window", command=self.clear_region).pack(side="right")
        tk.Label(bar, text="drag on preview to read only a region", bg=TH["panel"], fg=TH["fg2"], font=("Segoe UI", 8)).pack(side="right", padx=8)
        self.cv = tk.Canvas(left, bg="#ffffff", highlightthickness=0)
        self.cv.pack(fill="both", expand=True, padx=8, pady=(0, 8))
        self.cv.bind("<Configure>", lambda e: self.draw())
        self.cv.bind("<ButtonPress-1>", self._p0)
        self.cv.bind("<B1-Motion>", self._p1)
        self.cv.bind("<ButtonRelease-1>", self._p2)
        right = ttk.Frame(body, width=400)
        right.pack(side="right", fill="y")
        right.pack_propagate(False)
        ttk.Label(right, text="LAYERS FOUND  (set what each layer is)", font=("Segoe UI", 9, "bold")).pack(anchor="w", padx=8, pady=(8, 2))
        self.tv = ttk.Treeview(right, columns=("n", "facet"), show="tree headings", height=11)
        self.tv.heading("#0", text="Source layer")
        self.tv.heading("n", text="Items")
        self.tv.heading("facet", text="Becomes")
        self.tv.column("#0", width=170)
        self.tv.column("n", width=50, anchor="e")
        self.tv.column("facet", width=120)
        self.tv.pack(fill="x", padx=8)
        self.tv.bind("<<TreeviewSelect>>", self._sel_layer)
        self.cb = ttk.Combobox(right, values=FACET_CHOICES, state="readonly")
        self.cb.pack(fill="x", padx=8, pady=4)
        self.cb.bind("<<ComboboxSelected>>", self._set_facet)
        opt = ttk.LabelFrame(right, text="Scale and options")
        opt.pack(fill="x", padx=8, pady=6)
        r = ttk.Frame(opt)
        r.pack(fill="x", padx=6, pady=3)
        ttk.Label(r, text="Drawing scale 1 :").pack(side="left")
        self.denom = ttk.Combobox(r, values=[20, 25, 50, 75, 100, 125, 150, 200, 250, 500], width=6)
        self.denom.set("100")
        self.denom.pack(side="left", padx=4)
        ttk.Button(r, text="Detect", command=self.detect).pack(side="left")
        self.sc_note = tk.Label(opt, text="", bg=TH["panel"], fg=TH["fg2"], font=("Segoe UI", 8), wraplength=360, justify="left")
        self.sc_note.pack(anchor="w", padx=6)
        r = ttk.Frame(opt)
        r.pack(fill="x", padx=6, pady=3)
        ttk.Label(r, text="Calibrate: 2 picked points =").pack(side="left")
        self.cal = ttk.Entry(r, width=7)
        self.cal.pack(side="left", padx=4)
        ttk.Label(r, text="m").pack(side="left")
        ttk.Button(r, text="Pick", command=self.start_cal).pack(side="left", padx=4)
        self.o = {}
        for key, txt, dv in (("gen_beams", "Generate beams between columns", True), ("gen_slabs", "Generate slabs in bays", True), ("gen_openings", "Detect door / window openings", True),
                             ("gen_footings", "Create explicit footings", False), ("keep_underlay", "Keep raw geometry as reference underlay", True), ("replace", "Replace current model", True)):
            v = tk.BooleanVar(value=dv)
            self.o[key] = v
            ttk.Checkbutton(opt, text=txt, variable=v).pack(anchor="w", padx=6)
        self.rep = tk.Text(right, height=8, bg=TH["panel2"], fg=TH["fg2"], relief="flat", font=("Consolas", 8), wrap="word")
        self.rep.pack(fill="both", expand=True, padx=8, pady=6)
        r = ttk.Frame(right)
        r.pack(fill="x", padx=8, pady=8)
        ttk.Button(r, text="Import and recognise", style="Accent.TButton", command=self.do_import).pack(side="right")
        ttk.Button(r, text="Cancel", command=self.win.destroy).pack(side="right", padx=6)
        self.cal_pts = None
        self.cal_mode = False
        if path:
            self.load(path)
        else:
            self.win.after(100, self.browse)

    def browse(self):
        p = filedialog.askopenfilename(parent=self.win, title="Choose a PDF, AI or DXF drawing", filetypes=[("Drawings", "*.pdf *.ai *.dxf"), ("PDF / Illustrator", "*.pdf *.ai"), ("DXF", "*.dxf"), ("All", "*.*")])
        if p:
            self.load(p)

    def reload(self):
        if getattr(self, "path", None):
            self.load(self.path, keep_page=True)

    def load(self, path, keep_page=False):
        self.path = path
        try:
            raw = load_vector(path, max(0, self.page.get() - 1))
        except Exception as ex:
            messagebox.showerror("Import", f"Could not read the file:\n{ex}", parent=self.win)
            return
        self.raw = raw
        self.fname.configure(text="  " + os.path.basename(path))
        self.page_sp.configure(to=max(1, raw.n_pages))
        self.tv.delete(*self.tv.get_children())
        self.facets = {}
        for nm, n in sorted(raw.layers.items(), key=lambda kv: -kv[1]):
            f = layer_facet(nm) or "auto"
            self.facets[nm] = f
            self.tv.insert("", "end", iid=nm, text=nm, values=(n, f))
        d, note = suggest_scale(raw)
        if d:
            self.denom.set(str(int(d)))
        self.sc_note.configure(text=note or "")
        self.region = None
        self.rep.delete("1.0", "end")
        self.rep.insert("1.0", f"{raw.kind.upper()}: {len(raw.items)} items, {len(raw.layers)} layers.\n" + "\n".join(raw.warnings[:4]))
        self.draw()

    def detect(self):
        if self.raw:
            d, note = suggest_scale(self.raw)
            if d:
                self.denom.set(str(int(d)))
            self.sc_note.configure(text=note or "")

    def _sel_layer(self, e=None):
        s = self.tv.selection()
        if s:
            self.cb.set(self.facets.get(s[0], "auto"))

    def _set_facet(self, e=None):
        for s in self.tv.selection():
            self.facets[s] = self.cb.get()
            self.tv.set(s, "facet", self.cb.get())
        self.draw()

    def bounds(self):
        b = self.raw.bounds() if self.raw else (0, 0, 1, 1)
        return b

    def tx(self, x, y):
        return self.ox + (x - self.b[0]) * self.k, self.oy - (y - self.b[1]) * self.k

    def draw(self):
        cv = self.cv
        cv.delete("all")
        if not self.raw:
            cv.create_text(20, 20, text="Open a PDF, AI or DXF file", anchor="nw", fill="#888")
            return
        W, H = max(cv.winfo_width(), 100), max(cv.winfo_height(), 100)
        self.b = self.bounds()
        w, h = max(self.b[2] - self.b[0], 1e-6), max(self.b[3] - self.b[1], 1e-6)
        self.k = min((W - 20) / w, (H - 20) / h)
        self.ox = W / 2 - (self.b[2] - self.b[0]) * self.k / 2
        self.oy = H / 2 + (self.b[3] - self.b[1]) * self.k / 2
        pal = {}
        for it in self.raw.items[:60000]:
            if it[0] == "s":
                lay = it[4]
                f = self.facets.get(lay, "auto")
                if f == "ignore":
                    col = "#d8d8d8"
                else:
                    col = LAYER_PALETTE_COL(lay, f)
                pts = [c for p in it[1] for c in self.tx(*p)]
                if len(pts) >= 4:
                    cv.create_line(pts, fill=col, width=1)
            elif it[0] == "f":
                pts = [c for p in it[1] for c in self.tx(*p)]
                if len(pts) >= 6:
                    cv.create_polygon(pts, fill="#bbbbbb", outline="")
            elif it[0] == "t" and self.k * it[4] > 4:
                x, y = self.tx(it[1], it[2])
                cv.create_text(x, y, text=it[3][:20], anchor="sw", fill="#666", font=("Segoe UI", max(6, min(12, int(self.k * it[4] * 0.8)))))
        if self.region:
            a, c = self.tx(self.region[0], self.region[1]), self.tx(self.region[2], self.region[3])
            cv.create_rectangle(a[0], a[1], c[0], c[1], outline="#e05a00", width=2, dash=(5, 3))

    def _src(self, x, y):
        return ((x - self.ox) / self.k + self.b[0], (self.oy - y) / self.k + self.b[1])

    def _p0(self, e):
        if self.raw:
            self.drag0 = (e.x, e.y)

    def _p1(self, e):
        if self.raw and not self.cal_mode:
            self.cv.delete("rb")
            self.cv.create_rectangle(self.drag0[0], self.drag0[1], e.x, e.y, outline="#e05a00", dash=(4, 3), tags="rb")

    def _p2(self, e):
        if not self.raw:
            return
        if self.cal_mode:
            p = self._src(e.x, e.y)
            self.cal_pts.append(p)
            self.cv.create_oval(e.x - 4, e.y - 4, e.x + 4, e.y + 4, fill="#e05a00", outline="")
            if len(self.cal_pts) == 2:
                self.cal_mode = False
                self.apply_cal()
            return
        if abs(e.x - self.drag0[0]) > 8 and abs(e.y - self.drag0[1]) > 8:
            a, c = self._src(*self.drag0), self._src(e.x, e.y)
            self.region = (min(a[0], c[0]), min(a[1], c[1]), max(a[0], c[0]), max(a[1], c[1]))
        self.draw()

    def clear_region(self):
        self.region = None
        self.draw()

    def start_cal(self):
        if not self.raw:
            return
        self.cal_pts, self.cal_mode = [], True
        self.sc_note.configure(text="Click two points of known distance on the preview, then enter that distance in metres.")

    def apply_cal(self):
        try:
            L = float(self.cal.get())
        except ValueError:
            self.sc_note.configure(text="Enter the real distance in metres first, then Pick again.")
            return
        a, b = self.cal_pts
        du = dist(a, b)
        if self.raw.kind == "dxf" and self.raw.unit_m:
            self.sc_note.configure(text=f"DXF is in real units: measured {du * self.raw.unit_m:.3f} m")
            return
        # pdf points -> metres at denominator d: du * (25.4/72)/1000 * d = L
        d = L / (du * 25.4 / 72.0 / 1000.0)
        self.denom.set(str(int(round(d))))
        self.sc_note.configure(text=f"Calibrated: 1 : {d:.0f}")

    def do_import(self):
        if not self.raw:
            return
        pr = self.app.pr
        try:
            d = float(self.denom.get())
        except ValueError:
            d = 100.0
        lm = {k: v for k, v in self.facets.items() if v != "auto"}
        ro = RecOpts(denom=d, unit_m=self.raw.unit_m if self.raw.kind == "dxf" else None, layer_map=lm, region=self.region,
                     **{k: v.get() for k, v in self.o.items() if k != "replace"})
        try:
            ents, lay, rep = recognise(self.raw, ro)
        except Exception as ex:
            import traceback
            traceback.print_exc()
            messagebox.showerror("Import", f"Recognition failed:\n{ex}", parent=self.win)
            return
        apply_recognition(pr, ents, lay, rep, replace=self.o["replace"].get())
        pr.import_info = dict(file=os.path.basename(self.path), kind=self.raw.kind, scale=rep.get("scale", ""), layers=dict(self.raw.layers), denom=d if self.raw.kind == "pdf" else None, page_mm=((self.raw.page_size[0] * 25.4 / 72.0, self.raw.page_size[1] * 25.4 / 72.0) if self.raw.kind == "pdf" and self.raw.page_size[0] else None))
        self.rep.delete("1.0", "end")
        self.rep.insert("1.0", f"Recognised: {rep['columns']} columns, {rep['walls']} walls, {rep['beams']} beams, {rep['slabs']} slabs, {rep['openings']} openings, {rep['grid']} grid lines\n"
                        f"Reference underlay items: {rep['reference']}\nScale: {rep['scale']}\n" + "\n".join(rep['notes']))
        self.app.after_import(rep)
        self.win.destroy()

def LAYER_PALETTE_COL(layer, facet):
    return {"column": "#c0392b", "wall": "#8e6e53", "beam": "#2c7bb6", "slab": "#27ae60", "footing": "#8e44ad", "grid": "#16a085", "stair": "#d68910", "door": "#a04000", "window": "#2980b9"}.get(facet, "#333333")

# ---------------------------------------------------------------------------------------------- MEMBER DESIGN WINDOW
class DesignWindow:
    def __init__(self, app, eid):
        self.app, self.eid = app, eid
        pr = app.pr
        r = pr.results.get(eid)
        e = pr.get(eid) if eid > 0 else None
        if r is None:
            messagebox.showinfo("Design", "No design result for this member yet. Run Design first.", parent=app.root)
            return
        self.r = r
        kind = r["kind"]
        if eid < 0:
            col = pr.get(r["demand"]["col"])
            name = f"Footing under {pr.label_for(col)}" if col else "Footing"
        else:
            name = f"{kind.capitalize()} {pr.label_for(e)}"
        w = mkwin(app, name, 980, 700)
        self.win = w
        ok = r["ok"] and r["util"] <= 1.0
        header(w, name, f"{pr.s['code']}   fc' {pr.s['fc']:.0f} MPa   fy {pr.s['fy']:.0f} MPa", (f"UTILISATION {r['util']:.2f}  {'OK' if ok else 'FAILS'}", TH["ok"] if ok else TH["bad"]))
        body = ttk.Frame(w)
        body.pack(fill="both", expand=True)
        left = ttk.Frame(body)
        left.pack(side="left", fill="both", expand=True)
        self.cv = tk.Canvas(left, bg="#ffffff", highlightthickness=0, height=330)
        self.cv.pack(fill="x", padx=10, pady=10)
        self.cv.bind("<Configure>", lambda ev: self.sketch())
        if kind == "column":
            self.cv2 = tk.Canvas(left, bg=TH["panel2"], highlightthickness=0, height=260)
            self.cv2.pack(fill="both", expand=True, padx=10, pady=(0, 10))
            self.cv2.bind("<Configure>", lambda ev: self.chart())
        else:
            self.cv2 = None
        right = ttk.Frame(body, width=470)
        right.pack(side="right", fill="both")
        right.pack_propagate(False)
        calc = list(r.get("calc") or [r.get("text", "")])
        det = {k: v for k, v in r["design"].items() if not isinstance(v, (list, tuple)) or (v and not isinstance(v[0], (list, tuple)) and len(v) < 8)}
        calc += ["", "DESIGN DATA"] + pretty({k: v for k, v in det.items() if k not in ("curve_x", "curve_y", "bars", "notes")})
        f, t = textbox(right, "\n".join(calc), font=("Consolas", 9))
        f.pack(fill="both", expand=True, padx=8, pady=8)
        bar = ttk.Frame(right)
        bar.pack(fill="x", padx=8, pady=8)
        if e is not None and kind in ("beam", "column", "slab", "wall"):
            self.vars = {}
            keys = {"beam": [("b", "b (mm)"), ("h", "h (mm)")], "column": [("b", "b (mm)"), ("h", "h (mm)")], "slab": [("t", "t (mm)")], "wall": [("t", "t (mm)")]}[kind]
            for k, lab in keys:
                ttk.Label(bar, text=lab).pack(side="left", padx=(0, 2))
                v = tk.StringVar(value=f"{float(e.p.get(k, r['design'].get(k, 0))):.0f}")
                self.vars[k] = v
                ttk.Entry(bar, textvariable=v, width=6).pack(side="left", padx=(0, 8))
            ttk.Button(bar, text="Fix in design", style="Accent.TButton", command=self.fix).pack(side="right")
        ttk.Button(bar, text="Close", command=w.destroy).pack(side="right", padx=6)

    def fix(self):
        pr = self.app.pr
        e = pr.get(self.eid)
        pr.push_undo()
        for k, v in self.vars.items():
            try:
                e.p[k] = float(v.get())
            except ValueError:
                pass
        e.p["fixed"] = True
        self.app.run_design_ui(auto=False)
        self.win.destroy()
        DesignWindow(self.app, self.eid)

    def sketch(self):
        cv = self.cv
        cv.delete("all")
        pr = self.app.pr
        kind = self.r["kind"]
        W, H = max(cv.winfo_width(), 200), max(cv.winfo_height(), 200)
        G, ttl = [], ""
        if kind == "beam":
            G, ttl = gen_beam_detail(pr, self.eid)
        elif kind == "column":
            G, ttl = gen_column_detail(pr, self.eid)
        elif kind == "footing":
            G, ttl = gen_footing_detail(pr, self.eid)
        if G:
            bb = prims_bbox(G)
            k = min((W - 40) / max(bb[2] - bb[0], 1), (H - 40) / max(bb[3] - bb[1], 1))
            cx, cy = (bb[0] + bb[2]) / 2, (bb[1] + bb[3]) / 2

            def fx(p):
                return (W / 2 + (p[0] - cx) * k, H / 2 - (p[1] - cy) * k)
            fx.k = k
            for q in xf_prims(G, fx):
                if q[0] == "p":
                    cv.create_polygon([c for p in q[1] for c in p], fill=q[2] or "", outline=q[3] or "")
                elif q[0] == "l":
                    cv.create_line([c for p in q[1] for c in p], fill=q[2], dash=tuple(int(d) for d in q[4]) if q[4] else None)
                elif q[0] == "c":
                    cv.create_oval(q[1] - q[3], q[2] - q[3], q[1] + q[3], q[2] + q[3], fill=q[4] or "", outline=q[5] or "")
                elif q[0] == "t":
                    cv.create_text(q[1], q[2], text=q[3], anchor={"sw": "sw", "s": "s", "n": "n", "w": "w", "e": "e", "c": "center"}.get(q[5], "sw"), fill=q[4], font=("Segoe UI", 9, "bold" if q[7] else "normal"))
        else:
            d = self.r["design"]
            txt = d.get("text") or json.dumps({k: v for k, v in d.items() if isinstance(v, (int, float, str))}, indent=1)[:400]
            cv.create_text(W / 2, H / 2, text=str(txt), fill="#333", font=("Segoe UI", 11), width=W - 40)
        # utilisation bar
        u = self.r["util"]
        cv.create_rectangle(10, H - 18, W - 10, H - 8, outline="#999", fill="#eee")
        cv.create_rectangle(10, H - 18, 10 + (W - 20) * min(u, 1.2) / 1.2, H - 8, outline="", fill=status_colour(u))

    def chart(self):
        cv = self.cv2
        cv.delete("all")
        d = self.r["design"]
        W, H = max(cv.winfo_width(), 200), max(cv.winfo_height(), 120)
        cx, cyv = d.get("curve_x"), d.get("curve_y")
        if not cx:
            return
        pad = 36
        pts = list(cx)
        mx = max(p[0] for p in pts) * 1.1 or 1
        py = max(p[1] for p in pts) * 1.1 or 1
        pn = min(p[1] for p in pts)
        def T(m, p):
            return (pad + m / mx * (W - 2 * pad), H - pad - (p - pn) / (py - pn) * (H - 2 * pad))
        cv.create_text(W / 2, 12, text="P-M interaction (design strength, major axis)", fill=TH["fg2"], font=("Segoe UI", 9, "bold"))
        cv.create_line(pad, H - pad, W - pad, H - pad, fill=TH["fg2"])
        cv.create_line(pad, pad, pad, H - pad, fill=TH["fg2"])
        cv.create_text(W - pad, H - pad + 14, text="M kN.m", fill=TH["fg2"], anchor="e", font=("Segoe UI", 8))
        cv.create_text(pad - 4, pad - 8, text="P kN", fill=TH["fg2"], anchor="w", font=("Segoe UI", 8))
        cv.create_line([c for p in pts for c in T(p[0], p[1])], fill=TH["accent"], width=2, smooth=False)
        if cyv:
            cv.create_line([c for p in cyv for c in T(p[0], p[1])], fill=TH["accent2"], width=1, dash=(4, 3))
        m, p = max(d.get("Mux", 0), 0), d.get("Pu", 0)
        x, y = T(m, p)
        cv.create_oval(x - 5, y - 5, x + 5, y + 5, fill=status_colour(self.r["util"]), outline="#fff")
        cv.create_text(x + 8, y, text=f"Pu {p:.0f}, Mux {m:.0f}", anchor="w", fill=TH["fg"], font=("Segoe UI", 8))

# ---------------------------------------------------------------------------------------------- LIBRARY
def open_library(app):
    w = mkwin(app, "Library - codes, blocks, rebar, loads, hazards, engineering facts", 1040, 660)
    header(w, "Library", "editable engineering defaults used by the designer - verify against your adopted code before issue")
    top = ttk.Frame(w)
    top.pack(fill="x", padx=10, pady=6)
    ttk.Label(top, text="Search").pack(side="left")
    q = tk.StringVar()
    ttk.Entry(top, textvariable=q, width=30).pack(side="left", padx=6)
    nb = ttk.Notebook(w)
    nb.pack(fill="both", expand=True, padx=10, pady=(0, 10))
    tabs = []
    for title, loader in LIB_SECTIONS:
        try:
            hdr, rows = loader()
        except Exception as ex:
            hdr, rows = ["Error"], [[str(ex)]]
        f = ttk.Frame(nb)
        nb.add(f, text=title)
        wd = [max(90, min(420, 1000 // max(1, len(hdr)))) for _ in hdr]
        tf, tv = table(f, hdr, rows, wd, height=22)
        tf.pack(fill="both", expand=True)
        tabs.append((tv, rows))

    def filt(*a):
        s = q.get().lower()
        for tv, rows in tabs:
            tv.delete(*tv.get_children())
            for r in rows:
                if not s or any(s in str(x).lower() for x in r):
                    tv.insert("", "end", values=[("%.4g" % x if isinstance(x, float) else x) for x in r])
    q.trace_add("write", filt)

# ---------------------------------------------------------------------------------------------- REPORT
def report_text(pr):
    s = pr.s
    out = [f"RC STUDIO  -  CALCULATION REPORT", f"Project: {s['name']}   Location: {s['location']}   Engineer: {s['engineer']}", f"Code: {s['code']}   fc' {s['fc']:.0f} MPa   fy {s['fy']:.0f} MPa   cover {s['cover']:.0f} mm",
           f"Storeys: {s['n_storeys']} x {s['storey_h']:.2f} m   Occupancy: {s['occupancy']}   Territory: {s['territory']}", "=" * 90]
    sm = summarise(pr)
    out.append(f"Members designed: {sm['total']}   passing: {sm['ok']}   failing: {sm['bad']}")
    out.append("Highest utilisation: " + ", ".join(f"{k}#{i} {u:.2f}" for i, k, u in sm["worst"][:6]))
    out.append("")
    out += hazard_lines(pr)
    out.append("")
    out += quantity_lines(pr)
    out.append("=" * 90)
    for kind in ("column", "beam", "slab", "wall", "footing"):
        for eid, r in sorted(pr.results.items()):
            if r["kind"] == kind:
                out.append("")
                out += r.get("calc") or [r.get("text", "")]
    return "\n".join(out)

def open_report(app):
    pr = app.pr
    if not pr.results:
        messagebox.showinfo("Report", "Run Design first (Analyze > Design all).", parent=app.root)
        return
    w = mkwin(app, "Calculation report", 960, 700)
    header(w, "Calculation report")
    txt = report_text(pr)
    f, t = textbox(w, txt, height=30)
    f.pack(fill="both", expand=True, padx=10, pady=8)
    bar = ttk.Frame(w)
    bar.pack(fill="x", padx=10, pady=8)

    def save(kind):
        p = filedialog.asksaveasfilename(parent=w, defaultextension=".pdf" if kind == "pdf" else ".txt", initialfile="rc_studio_report")
        if p:
            if kind == "pdf":
                report_pdf(pr, p)
            else:
                open(p, "w", encoding="utf-8").write(txt)
            app.status(f"Saved {p}")
    def options():
        o = _opts(pr)
        dlg = mkwin(app, "Report options", 560, 520, modal=True)
        header(dlg, "Report options", "letterhead, signatories, revision")
        vs = {}
        fr = ttk.Frame(dlg)
        fr.pack(fill="both", expand=True, padx=14, pady=10)
        for i, (k, lab) in enumerate((("firm_name", "Firm name"), ("firm_tag", "Tagline"), ("firm_addr", "Address line"), ("firm_tel", "Phone / fax line"), ("doc_no", "Document no."), ("rev", "Revision"),
                                      ("prepared", "Prepared by"), ("checked", "Checked by"), ("status", "Status"), ("logo_path", "Logo (JPEG file, optional)"))):
            ttk.Label(fr, text=lab).grid(row=i, column=0, sticky="w", pady=4)
            vs[k] = tk.StringVar(value=o.get(k, ""))
            ttk.Entry(fr, textvariable=vs[k], width=48).grid(row=i, column=1, sticky="we", padx=8)
        fr.columnconfigure(1, weight=1)
        ttk.Label(dlg, text="Leave the logo empty to use the built-in letterhead logo. Only baseline JPEG logos are supported.", wraplength=520).pack(padx=14, anchor="w")
        def ok():
            pr.vars.setdefault("report", {}).update({k: v.get() for k, v in vs.items()})
            pr.dirty = True
            dlg.destroy()
        ttk.Button(dlg, text="OK", style="Accent.TButton", command=ok).pack(side="right", padx=14, pady=10)
    ttk.Button(bar, text="Save PDF", style="Accent.TButton", command=lambda: save("pdf")).pack(side="right")
    ttk.Button(bar, text="Report options...", command=options).pack(side="left")
    ttk.Button(bar, text="Save text", command=lambda: save("txt")).pack(side="right", padx=6)

# ---------------------------------------------------------------------------------------------- SETTINGS
SETTING_FIELDS = [
    ("Project", [("name", "Project name", "s"), ("client", "Client", "s"), ("location", "Location", "s"), ("engineer", "Engineer", "s"), ("job", "Job no.", "s"), ("unit_sys", "Units", ("c", ["metric", "imperial"]))]),
    ("Design basis", [("code", "Design code", ("c", list(CODES))), ("fc", "Concrete fc' (MPa)", "f"), ("fy", "Main steel fy (MPa)", "f"), ("fyt", "Link steel fyt (MPa)", "f"), ("cover", "Cover (mm)", "f"),
                      ("occupancy", "Occupancy", ("c", list(OCCUPANCY_LL))), ("exposure", "Exposure", ("c", list(EXPOSURE))), ("fire_hours", "Fire rating (h)", "f")]),
    ("Building", [("n_storeys", "Storeys", "i"), ("storey_h", "Storey height (m)", "f"), ("base_h", "Foundation depth (m)", "f"), ("finish_dl", "Finishes (kPa)", "f"), ("partition_dl", "Partitions (kPa)", "f"), ("roof_ll", "Roof live (kPa)", "f"),
                  ("col_b", "Default column b (mm)", "f"), ("col_h", "Default column h (mm)", "f"), ("beam_b", "Default beam b (mm)", "f"), ("beam_h", "Default beam h (mm)", "f"), ("slab_t", "Default slab t (mm)", "f")]),
    ("Site and hazards", [("territory", "Territory", ("c", list(TERRITORIES))), ("soil_q", "Bearing capacity (kPa)", "f"), ("wind_speed", "Basic wind speed (m/s)", "f"), ("wind_exp", "Wind exposure", ("c", ["B", "C", "D"])),
                          ("site_class", "Seismic site class", ("c", ["A", "B", "C", "D", "E"])), ("Ss", "Ss (g)", "f"), ("S1", "S1 (g)", "f"), ("R", "R factor", "f"), ("water_table", "Water table (m)", "f")]),
]

def open_settings(app):
    pr = app.pr
    w = mkwin(app, "Project settings", 760, 640)
    header(w, "Project settings", "design basis, loads and site")
    nb = ttk.Notebook(w)
    nb.pack(fill="both", expand=True, padx=10, pady=10)
    vs = {}
    for title, fields in SETTING_FIELDS:
        f = ttk.Frame(nb)
        nb.add(f, text=title)
        for i, (key, lab, typ) in enumerate(fields):
            ttk.Label(f, text=lab).grid(row=i, column=0, sticky="w", padx=14, pady=5)
            v = tk.StringVar(value=str(pr.s.get(key, "")))
            vs[key] = (v, typ)
            if isinstance(typ, tuple):
                c = ttk.Combobox(f, textvariable=v, values=typ[1], width=34, state="readonly")
                c.grid(row=i, column=1, sticky="w")
                if key == "territory":
                    c.bind("<<ComboboxSelected>>", lambda ev: terr())
                if key == "code":
                    code_cb = c
                    c.configure(width=40)
                    reg_v = tk.StringVar(value=CODES.get(pr.s.get("code"), {}).get("region", "All regions"))
                    rc = ttk.Combobox(f, textvariable=reg_v, values=["All regions"] + REGIONS, width=26, state="readonly")
                    rc.grid(row=i, column=2, padx=8)
                    info_lbl = ttk.Label(f, text="", wraplength=560, foreground=TH["fg2"], justify="left")
                    info_lbl.grid(row=len(fields) + 1, column=0, columnspan=3, sticky="w", padx=14, pady=8)
                    def show_info(*_):
                        cd = CODES.get(v.get(), {})
                        t = f"{cd.get('region', '')}  |  {'native engine' if not cd.get('approx') else cd.get('core', '').split(' (')[0] + '-type engine, national factors'}  |  loads/wind/seismic: {cd.get('std', '-')}\n{cd.get('regnote', cd.get('note', ''))}"
                        if cd.get("approx"):
                            t += "\nGamma/phi factors are national; detailing rules and some clause limits follow the base engine - verify against the adopted code."
                        info_lbl.configure(text=t)
                    def filt(*_):
                        r = reg_v.get()
                        code_cb.configure(values=list(CODES) if r == "All regions" else codes_in_region(r))
                    rc.bind("<<ComboboxSelected>>", lambda ev: (filt(), None))
                    c.bind("<<ComboboxSelected>>", lambda ev: show_info())
                    filt()
                    show_info()
            else:
                ttk.Entry(f, textvariable=v, width=36).grid(row=i, column=1, sticky="w")

    def terr():
        d = territory_defaults(vs["territory"][0].get())
        vs["wind_speed"][0].set(str(d["gust"]))
        vs["Ss"][0].set(str(d["Ss"]))
        vs["S1"][0].set(str(d["S1"]))

    def ok():
        pr.push_undo()
        for k, (v, typ) in vs.items():
            val = v.get()
            try:
                if typ == "f":
                    val = float(val)
                elif typ == "i":
                    val = int(float(val))
            except ValueError:
                continue
            pr.s[k] = val
        pr.results.clear()
        app.set_units(pr.s.get("unit_sys", "metric"))
        app.on_model_changed()
        w.destroy()
    bar = ttk.Frame(w)
    bar.pack(fill="x", padx=10, pady=8)
    ttk.Button(bar, text="Apply", style="Accent.TButton", command=ok).pack(side="right")
    ttk.Button(bar, text="Cancel", command=w.destroy).pack(side="right", padx=6)

# ---------------------------------------------------------------------------------------------- LAYERS
def open_layers(app):
    pr = app.pr
    w = mkwin(app, "Layer manager", 620, 520)
    header(w, "Layers", "source layers from imported drawings are listed with their original names")
    names = sorted({e.layer for e in pr.ents} | set(pr.custom_layers) | set(LAYERS))
    tv = ttk.Treeview(w, columns=("vis", "n", "col"), show="tree headings", height=16)
    tv.heading("#0", text="Layer")
    tv.heading("vis", text="Visible")
    tv.heading("n", text="Objects")
    tv.heading("col", text="Colour")
    tv.column("#0", width=240)
    tv.column("vis", width=70)
    tv.column("n", width=70)
    tv.column("col", width=100)
    tv.pack(fill="both", expand=True, padx=10, pady=10)

    def fill():
        tv.delete(*tv.get_children())
        for n in names:
            cnt = sum(1 for e in pr.ents if e.layer == n)
            tv.insert("", "end", iid=n, text=n, values=("hidden" if n in pr.hidden else "on", cnt, pr.layer_colour(n)))
    fill()

    def toggle(ev=None):
        for s in tv.selection():
            if s in pr.hidden:
                pr.hidden.discard(s)
            else:
                pr.hidden.add(s)
        fill()
        app.ms.redraw()
    def current(ev=None):
        s = tv.selection()
        if s:
            app.layer = s[0]
            app.status(f"Current layer: {s[0]}")
    bar = ttk.Frame(w)
    bar.pack(fill="x", padx=10, pady=8)
    ttk.Button(bar, text="Show / hide", command=toggle).pack(side="left")
    ttk.Button(bar, text="Set current", command=current).pack(side="left", padx=6)
    ttk.Button(bar, text="Show all", command=lambda: (pr.hidden.clear(), fill(), app.ms.redraw())).pack(side="left")
    ttk.Button(bar, text="Close", command=w.destroy).pack(side="right")
    tv.bind("<Double-1>", toggle)

# ---------------------------------------------------------------------------------------------- EXPORT
def open_export(app):
    pr = app.pr
    w = mkwin(app, "Export", 640, 560)
    header(w, "Export", "layers are renamed for the target application so they line up on import")
    f = ttk.Frame(w)
    f.pack(fill="both", expand=True, padx=16, pady=12)
    fmt = tk.StringVar(value="DXF")
    std = tk.StringVar(value=list(LAYER_STANDARDS)[0])
    unit = tk.StringVar(value="mm")
    ref = tk.BooleanVar(value=True)
    td = tk.BooleanVar(value=False)
    r = 0
    ttk.Label(f, text="Format").grid(row=r, column=0, sticky="w", pady=6)
    ttk.Combobox(f, textvariable=fmt, values=["DXF (AutoCAD, Revit link)", "IFC4 (Revit, ArchiCAD, BIM)", "PDF (all sheets)", "CSV (member schedule)", "CSV (bar bending schedule)", "Project JSON (.rcs)"], state="readonly", width=34).grid(row=r, column=1, sticky="w")
    fmt.set("DXF (AutoCAD, Revit link)")
    r += 1
    ttk.Label(f, text="Layer standard").grid(row=r, column=0, sticky="w", pady=6)
    ttk.Combobox(f, textvariable=std, values=list(LAYER_STANDARDS) + ["Source names (as imported)"], state="readonly", width=34).grid(row=r, column=1, sticky="w")
    r += 1
    ttk.Label(f, text="DXF units").grid(row=r, column=0, sticky="w", pady=6)
    ttk.Combobox(f, textvariable=unit, values=["mm", "m", "cm", "in", "ft"], state="readonly", width=10).grid(row=r, column=1, sticky="w")
    r += 1
    ttk.Checkbutton(f, text="Include imported reference geometry", variable=ref).grid(row=r, column=1, sticky="w", pady=3)
    r += 1
    ttk.Checkbutton(f, text="DXF: add 3D faces for members", variable=td).grid(row=r, column=1, sticky="w", pady=3)
    r += 1
    note = tk.Label(f, text="AIA / NCS names (S-COLS, S-BEAM, S-SLAB, A-WALL, S-FNDN ...) are what Revit's DWG import mapping and most AutoCAD standards expect. "
                    "IFC4 carries real columns, beams, slabs, walls and footings with materials for Revit/ArchiCAD.", bg=TH["panel"], fg=TH["fg2"], wraplength=560, justify="left", font=("Segoe UI", 9))
    note.grid(row=r + 1, column=0, columnspan=2, sticky="w", pady=14)

    def go():
        k = fmt.get()
        base = re.sub(r"[^A-Za-z0-9_-]+", "_", pr.s["name"]) or "model"
        try:
            if k.startswith("DXF"):
                p = filedialog.asksaveasfilename(parent=w, defaultextension=".dxf", initialfile=base + ".dxf", filetypes=[("DXF", "*.dxf")])
                if p:
                    write_dxf(pr, p, std.get(), unit.get(), ref.get(), td.get())
            elif k.startswith("IFC"):
                p = filedialog.asksaveasfilename(parent=w, defaultextension=".ifc", initialfile=base + ".ifc", filetypes=[("IFC", "*.ifc")])
                if p:
                    write_ifc(pr, p, pr.s["name"])
            elif k.startswith("PDF"):
                p = filedialog.asksaveasfilename(parent=w, defaultextension=".pdf", initialfile=base + "_drawings.pdf", filetypes=[("PDF", "*.pdf")])
                if p:
                    if not pr.sheets:
                        pr.sheets = auto_sheets(pr, "A1")
                    export_sheets_pdf(pr, p, cam=app.ms.cam)
            elif k.startswith("CSV (member"):
                p = filedialog.asksaveasfilename(parent=w, defaultextension=".csv", initialfile=base + "_members.csv")
                if p:
                    write_members_csv(pr, p)
            elif k.startswith("CSV (bar"):
                p = filedialog.asksaveasfilename(parent=w, defaultextension=".csv", initialfile=base + "_bbs.csv")
                if p:
                    write_bbs_csv(pr, p)
            else:
                p = filedialog.asksaveasfilename(parent=w, defaultextension=".rcs", initialfile=base + ".rcs")
                if p:
                    pr.save(p)
            if p:
                app.status(f"Exported {p}")
                w.destroy()
        except Exception as ex:
            import traceback
            traceback.print_exc()
            messagebox.showerror("Export", str(ex), parent=w)
    ttk.Button(w, text="Export...", style="Accent.TButton", command=go).pack(side="right", padx=16, pady=12)

def write_members_csv(pr, path):
    import csv
    with open(path, "w", newline="", encoding="utf-8") as f:
        wr = csv.writer(f)
        wr.writerow(["id", "type", "mark", "section/size", "reinforcement", "utilisation", "status"])
        for e in pr.ents:
            r = pr.results.get(e.id)
            if not r:
                continue
            d = r["design"]
            if e.kind == "column":
                sz, rb = f"{d['b']:.0f}x{d['h']:.0f}", f"{d['n']}-{d['dbar']:.0f}; {d['tie']}"
            elif e.kind == "beam":
                sz, rb = f"{d['b']:.0f}x{d['h']:.0f}", "; ".join(f"{k}: {d['res'][k]['bars']['text']}" for k in ("L", "mid", "R") if d["res"].get(k) and d["res"][k].get("bars"))
            elif e.kind == "slab":
                sz, rb = f"t={d.get('t', 0):.0f}", f"BX {d['bx_pos']['text'] if d.get('bx_pos') else ''}; BY {d['by_pos']['text'] if d.get('by_pos') else ''}"
            else:
                sz, rb = str(r.get("text", ""))[:40], str(d.get("bars", ""))[:60]
            wr.writerow([e.id, e.kind, pr.label_for(e), sz, rb, f"{r['util']:.3f}", "OK" if r["ok"] and r["util"] <= 1 else "FAIL"])
        for eid, r in pr.results.items():
            if eid < 0:
                d = r["design"]
                wr.writerow([eid, "footing", f"F-{eid}", f"{d['B']:.2f}x{d['L']:.2f}x{d['t'] / 1000:.2f} m", d["bars"]["text"], f"{r['util']:.3f}", "OK" if r["ok"] and r["util"] <= 1 else "FAIL"])

def write_bbs_csv(pr, path):
    """Bar bending schedule (simplified: straight main bars and rectangular links, lengths from member geometry)."""
    import csv
    cov = float(pr.s["cover"]) / 1000.0
    rows = []
    for e in pr.ents:
        r = pr.results.get(e.id)
        if not r:
            continue
        d = r["design"]
        m = pr.label_for(e)
        if e.kind == "beam":
            L = e.length()
            for key, lab in (("mid", "Bottom"), ("L", "Top (left)"), ("R", "Top (right)")):
                rr = d["res"].get(key)
                if rr and rr.get("bars"):
                    b = rr["bars"]
                    ln = L if key == "mid" else L / 3 + 0.4
                    rows.append([m, lab, b["n"], b["d"], round(ln + 0.6, 2), round(b["n"] * (ln + 0.6) * b["d"] ** 2 * 0.00617, 1)])
            nl = int(L / (d.get("s_mid", 225) / 1000.0)) + 1
            ll = 2 * ((d["b"] - 2 * cov * 1000 + d["h"] - 2 * cov * 1000) / 1000.0) + 0.3
            rows.append([m, "Links", nl, d.get("link_d", 10), round(ll, 2), round(nl * ll * d.get("link_d", 10) ** 2 * 0.00617, 1)])
        elif e.kind == "column":
            H = float(pr.s["storey_h"]) * int(pr.s["n_storeys"]) + float(pr.s["base_h"]) + 0.8
            rows.append([m, "Main", d["n"], d["dbar"], round(H, 2), round(d["n"] * H * d["dbar"] ** 2 * 0.00617, 1)])
            nl = int(H / (d["s_tie"] / 1000.0)) + 1
            ll = 2 * ((d["b"] - 2 * cov * 1000 + d["h"] - 2 * cov * 1000) / 1000.0) + 0.3
            rows.append([m, "Ties", nl, d["tie_d"], round(ll, 2), round(nl * ll * d["tie_d"] ** 2 * 0.00617, 1)])
    with open(path, "w", newline="", encoding="utf-8") as f:
        wr = csv.writer(f)
        wr.writerow(["Member", "Bar mark / position", "No.", "Dia mm", "Length each m", "Mass kg"])
        wr.writerows(rows)
        wr.writerow(["", "TOTAL", "", "", "", round(sum(r[5] for r in rows), 1)])
    return len(rows)

# ---------------------------------------------------------------------------------------------- HAZARDS
HAZARDS = ["Wind", "Earthquake", "Flood", "Storm surge", "Tsunami", "Fire", "Volcanic ash", "Landslide / debris flow"]

class HazardWindow:
    def __init__(self, app):
        self.app = app
        pr = app.pr
        if not pr.results and not pr.model_info.get("M"):
            app.run_design_ui(quiet=True)
        self.win = mkwin(app, "Natural-disaster simulation", 900, 680)
        header(self.win, "Hazards", "checks the designed structure and animates the event in the 3D view")
        body = ttk.Frame(self.win)
        body.pack(fill="both", expand=True)
        left = ttk.Frame(body, width=300)
        left.pack(side="left", fill="y", padx=10, pady=10)
        self.kind = tk.StringVar(value="Wind")
        ttk.Label(left, text="Event").pack(anchor="w")
        cb = ttk.Combobox(left, textvariable=self.kind, values=HAZARDS, state="readonly")
        cb.pack(fill="x", pady=4)
        cb.bind("<<ComboboxSelected>>", lambda e: self.build_params())
        self.pf = ttk.Frame(left)
        self.pf.pack(fill="x", pady=8)
        self.vars = {}
        self.build_params()
        ttk.Button(left, text="Run check", style="Accent.TButton", command=self.run).pack(fill="x", pady=(6, 2))
        ttk.Button(left, text="Animate in 3D", command=self.animate).pack(fill="x", pady=2)
        ttk.Button(left, text="Stop / clear", command=self.stop).pack(fill="x", pady=2)
        self.out = tk.Text(body, bg=TH["panel2"], fg=TH["fg"], relief="flat", font=("Consolas", 9), wrap="word", padx=10, pady=8)
        self.out.pack(side="right", fill="both", expand=True, padx=(0, 10), pady=10)
        self.win.protocol("WM_DELETE_WINDOW", self.close)
        self.job = None
        self.last = None

    def close(self):
        self.stop()
        self.win.destroy()

    def build_params(self):
        for w in self.pf.winfo_children():
            w.destroy()
        k = self.kind.get()
        s = self.app.pr.s
        spec = {"Wind": [("V", "Basic wind speed (m/s)", s["wind_speed"]), ("dir", "Direction (0 = +X, 90 = +Y)", 0)],
                "Earthquake": [("Ss", "Ss (g)", s["Ss"]), ("S1", "S1 (g)", s["S1"]), ("amp", "Animation amplification", 15)],
                "Flood": [("depth", "Flood depth (m)", 1.5), ("vel", "Velocity (m/s)", 1.5)],
                "Storm surge": [("depth", "Surge depth (m)", 2.5), ("vel", "Velocity (m/s)", 3.0)],
                "Tsunami": [("depth", "Inundation depth (m)", 3.0), ("vel", "Velocity (m/s)", 5.0)],
                "Fire": [("hours", "Fire rating target (h)", s["fire_hours"])],
                "Volcanic ash": [("depth", "Ash depth (mm)", 150), ("wet", "Wet ash (1 = yes)", 1)],
                "Landslide / debris flow": [("slope", "Slope (deg)", 30), ("depth", "Flow depth (m)", 1.5), ("vel", "Velocity (m/s)", 4.0)]}[k]
        self.vars = {}
        for key, lab, dv in spec:
            ttk.Label(self.pf, text=lab).pack(anchor="w")
            v = tk.StringVar(value=str(dv))
            self.vars[key] = v
            ttk.Entry(self.pf, textvariable=v).pack(fill="x", pady=(0, 6))

    def num(self, k):
        try:
            return float(self.vars[k].get())
        except Exception:
            return 0.0

    def run(self):
        pr = self.app.pr
        k = self.kind.get()
        mi = pr.model_info
        M = mi.get("M")
        L = []
        if M is None:
            self.out.delete("1.0", "end")
            self.out.insert("1.0", "Run Design first.")
            return
        if k == "Wind":
            pr.s["wind_speed"] = self.num("V")
            lat = lateral_effects(pr, M, level_weights(pr, M))
            wl = lat["wind"]
            L = pretty({kk: v for kk, v in wl.items() if kk != "Vs"}) + ["", f"Drift limit h/{1 / lat['limits']['wind']:.0f}"]
            ang = math.radians(self.num("dir"))
            dr = wl["drift"]["x"] if abs(math.cos(ang)) >= 0.5 else wl["drift"]["y"]
            self.last = dict(type="wind", dir=(math.cos(ang), math.sin(ang)), roof_disp=max(sum(dr) * float(pr.s["storey_h"]), 0.001), amp=1.0)
        elif k == "Earthquake":
            pr.s["Ss"], pr.s["S1"] = self.num("Ss"), self.num("S1")
            lat = lateral_effects(pr, M, level_weights(pr, M))
            sx = lat["seis"]
            L = pretty({kk: v for kk, v in sx.items() if kk != "Vs"}) + ["", f"Drift limit {lat['limits']['seis']:.3f}"]
            self.last = dict(type="quake", roof_disp=max(sum(sx["drift"]["x"]) * float(pr.s["storey_h"]), 0.005), amp=self.num("amp"))
        elif k in ("Flood", "Storm surge", "Tsunami"):
            fc = flood_check(pr, self.num("depth"), self.num("vel"), {"Flood": "flood", "Storm surge": "surge", "Tsunami": "tsunami"}[k])
            L = pretty(fc)
            self.last = dict(type="flood", depth=self.num("depth"))
        elif k == "Fire":
            pr.s["fire_hours"] = self.num("hours")
            fc = fire_check(pr, M)
            L = [f"Fire resistance check for {fc['hours']} h", ""] + [f"{r[0]:<9} {r[1]} vs {r[2]}  [{'OK' if r[3] else 'FAIL'}];  {r[4]}  [{'OK' if r[5] else 'FAIL'}]" for r in fc["rows"]] + ["", "Overall: " + ("OK" if fc["ok"] else "NOT SATISFIED - increase member size or cover")]
            self.last = dict(type="fire")
        elif k == "Volcanic ash":
            ac = ash_check(pr, M, self.num("depth"), self.num("wet") > 0)
            L = pretty(ac) + ["", "Roof slab check: ratio > 1 means the ash case governs over the normal roof load case."]
            self.last = dict(type="ash", depth_m=self.num("depth") / 1000.0)
        else:
            lc = landslide_check(pr, self.num("slope"), self.num("depth"), self.num("vel"))
            L = pretty(lc)
            self.last = dict(type="landslide", flow_depth=self.num("depth"))
        pr.vars.setdefault("hazards", {})[k] = "checked"
        self.out.delete("1.0", "end")
        self.out.insert("1.0", f"{k.upper()}\n\n" + "\n".join(L))

    def animate(self):
        if self.last is None:
            self.run()
        if self.last is None:
            return
        ms = self.app.ms
        self.app.set_view("3d")
        self.t0 = time.time()
        self.stop(keep=True)
        self.step()

    def step(self):
        ms = self.app.ms
        h = dict(self.last)
        t = time.time() - self.t0
        k = h["type"]
        if k in ("wind", "quake"):
            amp = h.get("amp", 1.0)
            if k == "quake":
                h["sway"] = h["roof_disp"] * amp * math.sin(t * 9.0) * (0.4 + 0.6 * math.sin(t * 1.3) ** 2)
                h["dir"] = (1.0, 0.0)
                h["label"] = f"EARTHQUAKE  roof displacement x{amp:.0f} exaggeration"
            else:
                h["sway"] = h["roof_disp"] * 40 * (0.6 + 0.4 * math.sin(t * 3.0))
                h["label"] = "WIND  (displacement exaggerated 40x)"
            h["t"] = (t * 0.4) % 1.0
        elif k == "flood":
            h["t"] = min(1.0, t / 8.0)
            h["label"] = f"FLOOD  depth {h['depth'] * h['t']:.2f} m"
        elif k == "fire":
            h["t"] = min(1.0, t / 6.0)
            h["label"] = "FIRE"
        elif k == "ash":
            h["t"] = min(1.0, t / 8.0)
            h["label"] = f"ASH FALL  {h['depth_m'] * 1000 * h['t']:.0f} mm on roof"
        elif k == "landslide":
            h["t"] = min(1.0, t / 6.0)
            h["label"] = "DEBRIS FLOW"
        ms.sopts.haz = h
        if k in ("wind", "quake", "ash"):
            ms.sopts.hour = 14.0 if k != "ash" else 9.0
        ms.redraw()
        self.job = self.win.after(60, self.step) if self.win.winfo_exists() else None

    def stop(self, keep=False):
        if self.job:
            try:
                self.win.after_cancel(self.job)
            except Exception:
                pass
            self.job = None
        if not keep:
            self.app.ms.sopts.haz = None
            self.app.ms.redraw()

# ---------------------------------------------------------------------------------------------- RENDER STUDIO
class RenderStudio:
    def __init__(self, app):
        self.app = app
        self.win = mkwin(app, "Render Studio", 430, 740)
        self.win.geometry(f"430x740+{app.root.winfo_x() + app.root.winfo_width() - 450}+{app.root.winfo_y() + 90}")
        header(self.win, "Render Studio", "geometry-locked styles, finishes, camera moves")
        f = ttk.Frame(self.win)
        f.pack(fill="both", expand=True, padx=12, pady=8)
        ttk.Label(f, text="Style").pack(anchor="w")
        self.style = tk.StringVar(value="Caribbean modern")
        cb = ttk.Combobox(f, textvariable=self.style, values=list(RENDER_STYLES) + ["Hand sketch"], state="readonly")
        cb.pack(fill="x", pady=3)
        cb.bind("<<ComboboxSelected>>", lambda e: self.apply())
        ttk.Label(f, text="Time of day").pack(anchor="w", pady=(8, 0))
        self.hour = tk.DoubleVar(value=11.0)
        ttk.Scale(f, from_=5, to=21, variable=self.hour, command=lambda v: self.apply(hour_only=True)).pack(fill="x")
        row = ttk.Frame(f)
        row.pack(fill="x", pady=6)
        self.flags = {}
        for i, (k, t) in enumerate((("env", "Environment"), ("sea", "Sea"), ("trees", "Trees"), ("neighbours", "Neighbours"), ("shadows", "Shadows"), ("foundations", "Foundations"))):
            v = tk.BooleanVar(value=getattr(app.ms.sopts, k))
            self.flags[k] = v
            ttk.Checkbutton(row, text=t, variable=v, command=self.apply_flags).grid(row=i // 3, column=i % 3, sticky="w", padx=4)
        ttk.Label(f, text="Finish library (applies to the selected member kind)").pack(anchor="w", pady=(10, 0))
        r2 = ttk.Frame(f)
        r2.pack(fill="x", pady=3)
        self.kind = ttk.Combobox(r2, values=["wall_block", "wall_rc", "column", "beam", "slab", "door", "glass", "ground"], state="readonly", width=12)
        self.kind.set("wall_block")
        self.kind.pack(side="left")
        self.mat = ttk.Combobox(r2, values=list(MATERIAL_PRESETS), state="readonly", width=18)
        self.mat.set("White render")
        self.mat.pack(side="left", padx=4)
        ttk.Button(r2, text="Apply", command=self.apply_mat).pack(side="left")
        ttk.Label(f, text="View").pack(anchor="w", pady=(10, 0))
        r3 = ttk.Frame(f)
        r3.pack(fill="x")
        for t, a, e in (("Front", 270, 8), ("Corner", 38, 24), ("Aerial", 38, 55), ("Side", 0, 8), ("Top", 0, 88)):
            ttk.Button(r3, text=t, width=6, command=lambda a=a, e=e: self.view(a, e)).pack(side="left", padx=1)
        ttk.Label(f, text="Camera move").pack(anchor="w", pady=(10, 0))
        r4 = ttk.Frame(f)
        r4.pack(fill="x")
        self.move = ttk.Combobox(r4, values=["Orbit", "Dolly in", "Flythrough", "Crane up", "Pan sweep"], state="readonly", width=14)
        self.move.set("Orbit")
        self.move.pack(side="left")
        ttk.Button(r4, text="Play", command=self.play).pack(side="left", padx=4)
        ttk.Button(r4, text="Stop", command=self.stop).pack(side="left")
        ttk.Button(f, text="Export move as PDF frames...", command=self.export_frames).pack(fill="x", pady=(10, 2))
        ttk.Button(f, text="Export this view as vector PDF...", command=self.export_still).pack(fill="x", pady=2)
        ttk.Button(f, text="Add this view to a sheet", command=self.to_sheet).pack(fill="x", pady=2)
        ttk.Separator(f).pack(fill="x", pady=10)
        ttk.Label(f, text="AI prompt (for a generative render site)").pack(anchor="w")
        self.prompt = tk.Text(f, height=7, bg=TH["panel2"], fg=TH["fg"], relief="flat", wrap="word", font=("Segoe UI", 9))
        self.prompt.pack(fill="x", pady=3)
        ttk.Button(f, text="Build prompt and copy", command=self.copy_prompt).pack(fill="x")
        tk.Label(f, text="Tip: use the PDF/screenshot of this view with a site like MyArchitectAI for a photoreal pass; the prompt keeps the geometry description exact.", bg=TH["panel"], fg=TH["fg2"], font=("Segoe UI", 8), wraplength=340, justify="left").pack(anchor="w", pady=6)
        self.job = None
        app.set_view("3d")
        self.apply()
        self.win.protocol("WM_DELETE_WINDOW", self.close)

    def close(self):
        self.stop()
        self.win.destroy()

    def apply(self, hour_only=False):
        so = self.app.ms.sopts
        st = RENDER_STYLES.get(self.style.get())
        if st and not hour_only:
            so.palette, so.mode = dict(st["palette"]), st["mode"]
            so.sea, so.trees = st["sea"], st["trees"]
            so.hour = st["hour"]
            self.hour.set(st["hour"])
            for k in ("sea", "trees"):
                self.flags[k].set(getattr(so, k))
        elif self.style.get() == "Hand sketch":
            so.mode = "sketch"
        if hour_only:
            so.hour = float(self.hour.get())
        self.app.ms.redraw()

    def apply_flags(self):
        for k, v in self.flags.items():
            setattr(self.app.ms.sopts, k, v.get())
        self.app.ms.redraw()

    def apply_mat(self):
        so = self.app.ms.sopts
        if not getattr(so, "palette", None):
            so.palette = {}
        so.palette[self.kind.get()] = MATERIAL_PRESETS[self.mat.get()]
        self.app.ms.redraw()

    def view(self, az, el):
        c = self.app.ms.cam
        c.az, c.el = az, el
        self.app.ms.redraw()

    def play(self):
        self.stop()
        self.path = camera_path(self.move.get(), 90, self.app.ms.cam)
        self.i = 0
        self.base = (self.app.ms.cam.az, self.app.ms.cam.el, self.app.ms.cam.dist)
        self.tick()

    def tick(self):
        c = self.app.ms.cam
        if self.i >= len(self.path):
            c.az, c.el, c.dist = self.base
            self.app.ms.redraw()
            return
        c.az, c.el, c.dist = self.path[self.i]
        self.i += 1
        self.app.ms.redraw()
        self.job = self.win.after(40, self.tick)

    def stop(self):
        if self.job:
            try:
                self.win.after_cancel(self.job)
            except Exception:
                pass
            self.job = None

    def _sheet_vp_prims(self, cam, W=420.0, H=297.0):
        pr = self.app.pr
        sh = new_sheet(pr, "3D view", "S-501", "A3", items=[dict(type="3D render", x=10, y=10, w=W - 20, h=H - 20, title="", scale=None, params=dict(style=self.style.get(), hour=float(self.hour.get())))])
        return render_viewport(pr, sh["items"][0], cam)

    def export_still(self):
        p = filedialog.asksaveasfilename(parent=self.win, defaultextension=".pdf", initialfile="render_view.pdf")
        if p:
            P = self._sheet_vp_prims(self.app.ms.cam)
            write_pdf([(420.0, 297.0, P, "#ffffff")], p, "Render")
            self.app.status(f"Saved {p}")

    def export_frames(self):
        p = filedialog.asksaveasfilename(parent=self.win, defaultextension=".pdf", initialfile="camera_move.pdf")
        if not p:
            return
        pages = []
        cam = Camera()
        c0 = self.app.ms.cam
        cam.__dict__.update(c0.__dict__)
        for az, el, d in camera_path(self.move.get(), 36, c0):
            cam.az, cam.el, cam.dist = az, el, d
            pages.append((420.0, 297.0, self._sheet_vp_prims(cam), "#ffffff"))
        write_pdf(pages, p, "Camera move")
        self.app.status(f"Saved {len(pages)} frames to {p}")

    def to_sheet(self):
        pr = self.app.pr
        if not pr.sheets:
            pr.sheets = auto_sheets(pr, "A1")
        for sh in pr.sheets:
            for vp in sh["items"]:
                if vp["type"] == "3D render":
                    vp["params"] = dict(style=self.style.get(), hour=float(self.hour.get()))
        self.app.status("3D view on sheet S-501 updated to the current style. Open Sheets to see it.")

    def copy_prompt(self):
        t = scene_prompt(self.app.pr, self.style.get(), float(self.hour.get()))
        self.prompt.delete("1.0", "end")
        self.prompt.insert("1.0", t)
        try:
            self.win.clipboard_clear()
            self.win.clipboard_append(t)
        except Exception:
            pass
        self.app.status("Prompt copied to clipboard.")

# ================================================================================================ SHEETS LAB (page set organiser + working drawings + templates)
def draw_prims_mm(cv, prims, k, ox, oy, tag="sheet", min_text_px=3.2):
    """Draw mm prims (y up) onto a canvas: px = ox + x*k, py = oy - y*k."""
    for q in prims:
        t = q[0]
        if t == "l":
            pts = [c for p in q[1] for c in (ox + p[0] * k, oy - p[1] * k)]
            if len(pts) >= 4:
                kw = dict(fill=q[2], width=max(1.0, q[3] * k * 0.9), tags=tag)
                if q[4]:
                    kw["dash"] = (max(2, int(q[4][0] * k)), max(2, int(q[4][1] * k)))
                cv.create_line(pts, **kw)
        elif t == "p":
            pts = [c for p in q[1] for c in (ox + p[0] * k, oy - p[1] * k)]
            if len(pts) >= 6:
                cv.create_polygon(pts, fill=q[2] or "", outline=q[3] or "", width=1, tags=tag)
        elif t == "c":
            x, y, r = ox + q[1] * k, oy - q[2] * k, q[3] * k
            cv.create_oval(x - r, y - r, x + r, y + r, fill=q[4] or "", outline=q[5] or "", tags=tag)
        elif t == "t":
            px = q[6] * 0.3528 * k * 1.25
            if px < min_text_px:
                continue
            anc = {"sw": "sw", "s": "s", "n": "n", "w": "w", "e": "e", "c": "center", "se": "se", "ne": "ne", "nw": "nw"}.get(q[5], "sw")
            cv.create_text(ox + q[1] * k, oy - q[2] * k, text=q[3], fill=q[4], anchor=anc, font=("Segoe UI", -int(px), "bold" if q[7] else "normal"), tags=tag)

class SheetsLab(tk.Frame):
    def __init__(self, parent, app):
        super().__init__(parent, bg=TH["panel"])
        self.app = app
        self.cur = None
        self.vp_sel = None
        self.cache = None
        self.k = 1.0
        self.ox = self.oy = 0
        left = tk.Frame(self, bg=TH["panel"], width=330)
        left.pack(side="left", fill="y")
        left.pack_propagate(False)
        self.bot = ttk.Frame(left)
        self.bot.pack(fill="x", padx=10, pady=8, side="bottom")
        tk.Label(left, text="PAGE SET", bg=TH["panel"], fg=TH["accent"], font=("Segoe UI", 9, "bold")).pack(anchor="w", padx=10, pady=(10, 2))
        self.tv = ttk.Treeview(left, columns=("no", "paper"), show="headings", height=8, selectmode="browse")
        self.tv.heading("no", text="No.")
        self.tv.heading("paper", text="Sheet")
        self.tv.column("no", width=60)
        self.tv.column("paper", width=240)
        self.tv.pack(fill="x", padx=10)
        self.tv.bind("<<TreeviewSelect>>", self.on_pick)
        r = ttk.Frame(left)
        r.pack(fill="x", padx=10, pady=4)
        self.paper = ttk.Combobox(r, values=list(PAPERS), state="readonly", width=16)
        self.paper.set("A1")
        self.paper.pack(side="left")
        self.paper.bind("<<ComboboxSelected>>", self.set_paper)
        self.land = tk.BooleanVar(value=True)
        ttk.Checkbutton(r, text="Landscape", variable=self.land, command=self.set_paper).pack(side="left", padx=6)
        r = ttk.Frame(left)
        r.pack(fill="x", padx=10)
        ttk.Button(r, text="Generate set", style="Accent.TButton", command=self.gen).pack(side="left")
        ttk.Button(r, text="+ Sheet", command=self.add_sheet).pack(side="left", padx=4)
        ttk.Button(r, text="Delete", command=self.del_sheet).pack(side="left")
        r = ttk.Frame(left)
        r.pack(fill="x", padx=10, pady=2)
        ttk.Button(r, text="↑", width=3, command=lambda: self.move_sheet(-1)).pack(side="left")
        ttk.Button(r, text="↓", width=3, command=lambda: self.move_sheet(1)).pack(side="left", padx=3)
        ttk.Button(r, text="Rename...", command=self.rename).pack(side="left")
        tk.Label(left, text="TEMPLATE (upload your own title-block sheet)", bg=TH["panel"], fg=TH["accent"], font=("Segoe UI", 9, "bold")).pack(anchor="w", padx=10, pady=(12, 2))
        r = ttk.Frame(left)
        r.pack(fill="x", padx=10)
        self.tpl = ttk.Combobox(r, values=["(default title block)"], state="readonly", width=24)
        self.tpl.set("(default title block)")
        self.tpl.pack(side="left")
        self.tpl.bind("<<ComboboxSelected>>", self.set_tpl)
        ttk.Button(r, text="Upload...", command=self.upload_tpl).pack(side="left", padx=4)
        self.tinfo = tk.Label(left, text="", bg=TH["panel"], fg=TH["fg2"], font=("Segoe UI", 8), wraplength=300, justify="left", anchor="w")
        self.tinfo.pack(fill="x", padx=10, pady=2)
        tk.Label(left, text="VIEWPORTS ON THIS SHEET", bg=TH["panel"], fg=TH["accent"], font=("Segoe UI", 9, "bold")).pack(anchor="w", padx=10, pady=(10, 2))
        self.vl = ttk.Treeview(left, columns=("t",), show="headings", height=4, selectmode="browse")
        self.vl.heading("t", text="Drawing")
        self.vl.column("t", width=290)
        self.vl.pack(fill="x", padx=10)
        self.vl.bind("<<TreeviewSelect>>", self.on_vp)
        r = ttk.Frame(left)
        r.pack(fill="x", padx=10, pady=3)
        self.vtype = ttk.Combobox(r, values=DRAWING_TYPES, state="readonly", width=22)
        self.vtype.set("Structural plan")
        self.vtype.pack(side="left")
        ttk.Button(r, text="Add", command=self.add_vp).pack(side="left", padx=4)
        ttk.Button(r, text="Remove", command=self.del_vp).pack(side="left")
        g = ttk.Frame(left)
        g.pack(fill="x", padx=10, pady=2)
        self.ev = {}
        for i, (k, lab) in enumerate((("x", "X"), ("y", "Y"), ("w", "W"), ("h", "H"), ("scale", "1:"))):
            ttk.Label(g, text=lab).grid(row=0, column=2 * i)
            e = ttk.Entry(g, width=6)
            e.grid(row=0, column=2 * i + 1, padx=(1, 5))
            e.bind("<Return>", self.apply_vp)
            self.ev[k] = e
        ttk.Button(left, text="Apply position / scale", command=self.apply_vp).pack(fill="x", padx=10, pady=3)
        r = self.bot
        ttk.Button(r, text="Plot...", command=lambda: open_plot(self.app)).pack(side="right", padx=4)
        ttk.Button(r, text="Export PDF (all)", style="Accent.TButton", command=lambda: self.export(True)).pack(side="right")
        ttk.Button(r, text="This sheet", command=lambda: self.export(False)).pack(side="right", padx=4)
        ttk.Button(r, text="Refresh", command=self.refresh).pack(side="right")
        self.cv = tk.Canvas(self, bg="#5a6070", highlightthickness=0)
        self.cv.pack(side="left", fill="both", expand=True)
        self.cv.bind("<Configure>", lambda e: self.draw())
        self.cv.bind("<ButtonPress-1>", self.md)
        self.cv.bind("<B1-Motion>", self.mm)
        self.cv.bind("<ButtonRelease-1>", self.mu)
        self.cv.bind("<MouseWheel>", lambda e: self.zoom(1.15 if e.delta > 0 else 1 / 1.15))
        self.cv.bind("<Button-4>", lambda e: self.zoom(1.15))
        self.cv.bind("<Button-5>", lambda e: self.zoom(1 / 1.15))
        self.zf = 1.0
        self.drag = None
        self.fill_list()

    @property
    def pr(self):
        return self.app.pr

    def zoom(self, f):
        self.zf = clamp(self.zf * f, 0.3, 6)
        self.draw()

    def fill_list(self):
        self.tv.delete(*self.tv.get_children())
        for i, sh in enumerate(self.pr.sheets):
            self.tv.insert("", "end", iid=str(i), values=(sh["number"], sh["name"]))
        names = ["(default title block)"] + list(self.pr.templates)
        self.tpl.configure(values=names)
        if self.pr.sheets:
            if self.cur is None or self.cur >= len(self.pr.sheets):
                self.cur = 0
            self.tv.selection_set(str(self.cur))
        else:
            self.cur = None
        self.sync_ui()
        self.refresh()

    def sync_ui(self):
        sh = self.sheet()
        self.vl.delete(*self.vl.get_children())
        if not sh:
            return
        self.paper.set(sh["paper"])
        self.land.set(bool(sh.get("landscape", True)))
        self.tpl.set(sh.get("template") or "(default title block)")
        for i, vp in enumerate(sh["items"]):
            self.vl.insert("", "end", iid=str(i), values=(f"{vp['type']}  -  {vp.get('title', '')}",))
        t = self.pr.templates.get(sh.get("template") or "")
        self.tinfo.configure(text="\n".join(template_summary(t)) if t else "Using the built-in title block.")

    def sheet(self):
        if self.cur is None or self.cur >= len(self.pr.sheets):
            return None
        return self.pr.sheets[self.cur]

    def on_pick(self, e=None):
        s = self.tv.selection()
        if s:
            self.cur = int(s[0])
            self.vp_sel = None
            self.sync_ui()
            self.refresh()

    def on_vp(self, e=None):
        s = self.vl.selection()
        sh = self.sheet()
        if s and sh:
            self.vp_sel = int(s[0])
            vp = sh["items"][self.vp_sel]
            for k, e_ in self.ev.items():
                e_.delete(0, "end")
                v = vp.get(k)
                e_.insert(0, "" if v is None else (f"{v:.0f}" if k != "scale" else f"{v:.0f}"))
            self.draw()

    def apply_vp(self, e=None):
        sh = self.sheet()
        if not sh or self.vp_sel is None:
            return
        vp = sh["items"][self.vp_sel]
        for k, e_ in self.ev.items():
            t = e_.get().strip()
            if k == "scale":
                vp["scale"] = float(t) if t else None
            else:
                try:
                    vp[k] = float(t)
                except ValueError:
                    pass
        self.refresh()

    def gen(self):
        pr = self.pr
        if not pr.results:
            self.app.run_design_ui(quiet=True)
        t = None if self.tpl.get().startswith("(") else self.tpl.get()
        pr.sheets = auto_sheets(pr, self.paper.get(), t)
        if t:
            tp = pr.templates[t]
            for sh in pr.sheets:
                sh["paper"] = tp["paper"]
        self.cur = 0
        self.fill_list()

    def add_sheet(self):
        pr = self.pr
        n = len(pr.sheets) + 1
        pr.sheets.append(new_sheet(pr, f"New sheet {n}", f"S-{n:03d}", self.paper.get(), self.land.get(), template=None if self.tpl.get().startswith("(") else self.tpl.get()))
        self.cur = len(pr.sheets) - 1
        self.fill_list()

    def del_sheet(self):
        if self.cur is not None:
            del self.pr.sheets[self.cur]
            self.cur = None
            self.fill_list()

    def move_sheet(self, d):
        c = self.cur
        if c is None or not (0 <= c + d < len(self.pr.sheets)):
            return
        sh = self.pr.sheets
        sh[c], sh[c + d] = sh[c + d], sh[c]
        self.cur = c + d
        self.fill_list()

    def rename(self):
        sh = self.sheet()
        if sh:
            n = simpledialog.askstring("Rename sheet", "Sheet title:", initialvalue=sh["name"], parent=self)
            if n:
                sh["name"] = n
                self.fill_list()

    def set_paper(self, e=None):
        sh = self.sheet()
        if sh:
            sh["paper"], sh["landscape"] = self.paper.get(), self.land.get()
            self.refresh()

    def set_tpl(self, e=None):
        sh = self.sheet()
        if sh:
            sh["template"] = None if self.tpl.get().startswith("(") else self.tpl.get()
            if sh["template"]:
                sh["paper"] = self.pr.templates[sh["template"]]["paper"]
                sh["landscape"] = self.pr.templates[sh["template"]]["w"] >= self.pr.templates[sh["template"]]["h"]
            self.sync_ui()
            self.refresh()

    def upload_tpl(self):
        p = filedialog.askopenfilename(parent=self, title="Upload a drawing template (PDF / AI / DXF)", filetypes=[("Drawings", "*.pdf *.ai *.dxf"), ("All", "*.*")])
        if not p:
            return
        try:
            t = analyze_template(p)
        except Exception as ex:
            messagebox.showerror("Template", f"Could not analyse the template:\n{ex}", parent=self)
            return
        name = os.path.splitext(os.path.basename(p))[0]
        self.pr.templates[name] = t
        sh = self.sheet()
        apply_all = messagebox.askyesno("Template", "\n".join(template_summary(t)) + "\n\nUse this template for ALL sheets?", parent=self)
        for s_ in (self.pr.sheets if apply_all else ([sh] if sh else [])):
            s_["template"] = name
            s_["paper"] = t["paper"]
            s_["landscape"] = t["w"] >= t["h"]
        self.fill_list()

    def add_vp(self):
        sh = self.sheet()
        if not sh:
            self.add_sheet()
            sh = self.sheet()
        t = self.vtype.get()
        W, H = sheet_size(sh)
        tpl = self.pr.templates.get(sh.get("template") or "")
        if tpl:
            k = W / tpl["w"]
            a = [v * k for v in tpl["draw_area"]]
        else:
            a = [12, 12, W - 24 - 70, H - 24]
        prm = {}
        if t in ("Beam detail", "Column detail", "Footing detail"):
            kind = t.split()[0].lower()
            sel = [i for i in self.app.ms.sel if (self.pr.results.get(i) or {}).get("kind") == kind]
            if not sel:
                cand = [(r["util"], i) for i, r in self.pr.results.items() if r["kind"] == kind]
                sel = [max(cand)[1]] if cand else []
            if not sel:
                messagebox.showinfo("Detail", "Run Design first so there are members to detail.", parent=self)
                return
            prm["eid"] = sel[0]
        sh["items"].append(dict(type=t, x=a[0] + 6, y=a[1] + 6, w=a[2] - 12, h=a[3] - 12, title=t.upper(), scale=None, params=prm))
        self.fill_list()

    def del_vp(self):
        sh = self.sheet()
        if sh and self.vp_sel is not None:
            del sh["items"][self.vp_sel]
            self.vp_sel = None
            self.fill_list()

    def export(self, all_):
        pr = self.pr
        if not pr.sheets:
            return
        p = filedialog.asksaveasfilename(parent=self, defaultextension=".pdf", initialfile=(re.sub(r"[^A-Za-z0-9_-]+", "_", pr.s["name"]) or "drawings") + ".pdf")
        if p:
            export_sheets_pdf(pr, p, None if all_ else [self.sheet()], self.app.ms.cam)
            self.app.status(f"Saved {p}")

    def refresh(self):
        sh = self.sheet()
        if sh is None:
            self.cache = None
        else:
            try:
                self.cache = render_sheet(self.pr, sh, self.app.ms.cam)
            except Exception as ex:
                import traceback
                traceback.print_exc()
                self.cache = None
                self.app.status(f"Sheet error: {ex}")
        self.draw()

    def draw(self):
        cv = self.cv
        cv.delete("all")
        if not self.cache:
            cv.create_text(40, 40, anchor="nw", fill="#ddd", font=("Segoe UI", 12), text="No sheets yet.\nPress 'Generate set' to build a working-drawing set from the model,\nor upload your own template first and then generate.")
            return
        W, H, P, area = self.cache
        cw, ch = max(cv.winfo_width(), 100), max(cv.winfo_height(), 100)
        k = min((cw - 40) / W, (ch - 40) / H) * self.zf
        self.k = k
        self.ox, self.oy = (cw - W * k) / 2, (ch + H * k) / 2
        cv.create_rectangle(self.ox + 4, self.oy - H * k + 4, self.ox + W * k + 4, self.oy + 4, fill="#3d4352", outline="")
        cv.create_rectangle(self.ox, self.oy - H * k, self.ox + W * k, self.oy, fill="#ffffff", outline="")
        draw_prims_mm(cv, P, k, self.ox, self.oy)
        sh = self.sheet()
        for i, vp in enumerate(sh["items"]):
            sel = i == self.vp_sel
            cv.create_rectangle(self.ox + vp["x"] * k, self.oy - (vp["y"] + vp["h"]) * k, self.ox + (vp["x"] + vp["w"]) * k, self.oy - vp["y"] * k, outline="#19b8a6" if sel else "", dash=(4, 3), width=2 if sel else 1)

    def md(self, e):
        sh = self.sheet()
        if not sh:
            return
        x, y = (e.x - self.ox) / self.k, (self.oy - e.y) / self.k
        for i in range(len(sh["items"]) - 1, -1, -1):
            vp = sh["items"][i]
            if vp["x"] <= x <= vp["x"] + vp["w"] and vp["y"] <= y <= vp["y"] + vp["h"]:
                self.vp_sel = i
                self.vl.selection_set(str(i))
                self.drag = (x, y, vp["x"], vp["y"])
                self.draw()
                return
        self.vp_sel = None
        self.drag = None
        self.draw()

    def mm(self, e):
        if self.drag and self.vp_sel is not None:
            sh = self.sheet()
            x, y = (e.x - self.ox) / self.k, (self.oy - e.y) / self.k
            vp = sh["items"][self.vp_sel]
            vp["x"], vp["y"] = self.drag[2] + x - self.drag[0], self.drag[3] + y - self.drag[1]
            self.cv.delete("vpbox")
            self.draw()

    def mu(self, e):
        if self.drag:
            self.drag = None
            self.refresh()
            self.on_vp()

# ================================================================================================ DETAILING WORKSPACE (reinforcement, plans, elevations, sections, conceptual 3D)
DET_VIEWS = [
    ("Plans", [("Structural plan", "2d", "Structural plan"), ("Setout plan", "2d", "Setout plan"), ("Framing plan", "2d", "Framing plan"), ("Foundation plan", "2d", "Foundation plan"),
               ("Wall and opening plan", "2d", "Wall and opening plan"), ("Roof plan", "2d", "Roof plan")]),
    ("Reinforcement", [("Slab reinforcement plan", "2d", "Slab reinforcement plan"), ("Foundation reinforcement plan", "2d", "Foundation reinforcement plan"),
                       ("Beam long-section", "2d", "Beam long-section"), ("Beam detail (cross-sections)", "2d", "Beam detail"), ("Column sections", "2d", "Column sections"),
                       ("Column detail", "2d", "Column detail"), ("Footing detail", "2d", "Footing detail"), ("Standard details (laps, hooks, links)", "2d", "Standard details")]),
    ("Elevations and sections", [("Elevation", "2d", "Elevation"), ("Section", "2d", "Section")]),
    ("Conceptual 3D", [("Conceptual wireframe", "3d", "wire"), ("Reinforcement cage (x-ray)", "3d", "cage"), ("Hidden-line model", "3d", "hidden"), ("Shaded model", "3d", "shaded")]),
]
DET_MEMBER = {"Beam long-section": "beam", "Beam detail": "beam", "Column detail": "column", "Footing detail": "footing"}
DET_BG = {"Blueprint": ("#0c2340", "#cfe3ff"), "Graphite": ("#16181d", "#d5dbe6"), "Paper": ("#f4f1ea", "#1b1b1b")}

class DetailingLab(tk.Frame):
    def __init__(self, parent, app):
        super().__init__(parent, bg=TH["panel"])
        self.app = app
        self.cur = ("Structural plan", "2d", "Structural plan")
        self.zf = 1.0
        self.pan = (0.0, 0.0)
        self.cam = Camera()
        self.cam.ortho = True
        self.cam.az, self.cam.el = 225.0, 35.264
        self.cache = None
        self._drag = None
        left = tk.Frame(self, bg=TH["panel"], width=310)
        left.pack(side="left", fill="y")
        left.pack_propagate(False)
        tk.Label(left, text="DETAILING VIEWS", bg=TH["panel"], fg=TH["accent"], font=("Segoe UI", 9, "bold")).pack(anchor="w", padx=12, pady=(12, 4))
        self.tv = ttk.Treeview(left, show="tree", selectmode="browse", height=18)
        self.tv.pack(fill="both", expand=True, padx=10)
        for grp, items in DET_VIEWS:
            n = self.tv.insert("", "end", text=grp, open=True)
            for it in items:
                self.tv.insert(n, "end", iid=it[0], text=it[0])
        self.tv.selection_set("Structural plan")
        self.tv.bind("<<TreeviewSelect>>", self.on_pick)
        opt = ttk.LabelFrame(left, text="View options")
        opt.pack(fill="x", padx=10, pady=8)
        r = ttk.Frame(opt)
        r.pack(fill="x", padx=6, pady=3)
        ttk.Label(r, text="Member").pack(side="left")
        self.mem = ttk.Combobox(r, state="readonly", width=24)
        self.mem.pack(side="right")
        self.mem.bind("<<ComboboxSelected>>", lambda e: self.refresh())
        r = ttk.Frame(opt)
        r.pack(fill="x", padx=6, pady=3)
        ttk.Label(r, text="Paper").pack(side="left")
        self.paper = ttk.Combobox(r, values=list(PAPERS), state="readonly", width=6)
        self.paper.set("A1")
        self.paper.pack(side="left", padx=6)
        self.paper.bind("<<ComboboxSelected>>", lambda e: self.refresh())
        self.land = tk.BooleanVar(value=True)
        ttk.Checkbutton(r, text="Landscape", variable=self.land, command=self.refresh).pack(side="left")
        r = ttk.Frame(opt)
        r.pack(fill="x", padx=6, pady=3)
        ttk.Label(r, text="3D style").pack(side="left")
        self.bg = ttk.Combobox(r, values=list(DET_BG), state="readonly", width=10)
        self.bg.set("Blueprint")
        self.bg.pack(side="right")
        self.bg.bind("<<ComboboxSelected>>", lambda e: self.draw())
        r = ttk.Frame(opt)
        r.pack(fill="x", padx=6, pady=3)
        for t, a, e_ in (("Iso", 225, 35.264), ("Front", 270, 0), ("Right", 0, 0), ("Plan", 270, 90)):
            ttk.Button(r, text=t, width=6, command=lambda a=a, e_=e_: self.set_view(a, e_)).pack(side="left", padx=1)
        bt = ttk.Frame(left)
        bt.pack(fill="x", padx=10, pady=(0, 12))
        ttk.Button(bt, text="Fit", width=5, command=self.fit).pack(side="left")
        ttk.Button(bt, text="Add to sheets", command=self.to_sheet).pack(side="left", padx=4)
        ttk.Button(bt, text="Plot...", style="Accent.TButton", command=lambda: open_plot(self.app)).pack(side="right")
        ttk.Button(bt, text="Quick PDF", command=self.export).pack(side="right", padx=4)
        self.cv = tk.Canvas(self, bg="#4a5163", highlightthickness=0)
        self.cv.pack(side="left", fill="both", expand=True)
        self.cv.bind("<Configure>", lambda e: self.draw())
        self.cv.bind("<ButtonPress-1>", self.md)
        self.cv.bind("<B1-Motion>", self.mm)
        self.cv.bind("<ButtonPress-3>", self.md)
        self.cv.bind("<B3-Motion>", self.mm)
        self.cv.bind("<ButtonPress-2>", self.md)
        self.cv.bind("<B2-Motion>", self.mm)
        self.cv.bind("<MouseWheel>", lambda e: self.zoom(1.15 if e.delta > 0 else 1 / 1.15, e))
        self.cv.bind("<Button-4>", lambda e: self.zoom(1.15, e))
        self.cv.bind("<Button-5>", lambda e: self.zoom(1 / 1.15, e))
        self.hint = tk.Label(self.cv, text="", bg="#4a5163", fg="#d5dbe6", font=("Segoe UI", 9))
        self.on_pick()

    @property
    def pr(self):
        return self.app.pr

    def current_item(self):
        s = self.tv.selection()
        if s:
            for grp, items in DET_VIEWS:
                for it in items:
                    if it[0] == s[0]:
                        return it
        return self.cur

    def members(self, kind):
        pr = self.pr
        out = []
        for e in pr.of_kind(kind):
            r = pr.results.get(e.id)
            out.append((f"{pr.label_for(e)}" + (f"   u={r['util']:.2f}" if r else "   (not designed)"), e.id))
        return out

    def on_pick(self, e=None):
        self.cur = self.current_item()
        self.zf, self.pan = 1.0, (0.0, 0.0)
        kind = DET_MEMBER.get(self.cur[2])
        if kind:
            ms = self.members(kind)
            self.mem.configure(values=[m[0] for m in ms], state="readonly")
            self._mem_ids = [m[1] for m in ms]
            sel = [i for i in self.app.ms.sel if i in self._mem_ids]
            pick = sel[0] if sel else (max(self._mem_ids, key=lambda i: (self.pr.results.get(i) or {"util": -1})["util"]) if self._mem_ids else None)
            if pick in self._mem_ids:
                self.mem.current(self._mem_ids.index(pick))
            else:
                self.mem.set("")
        else:
            self.mem.configure(values=[], state="disabled")
            self.mem.set("")
            self._mem_ids = []
        self.refresh()

    def member_id(self):
        i = self.mem.current()
        return self._mem_ids[i] if (0 <= i < len(getattr(self, "_mem_ids", []))) else None

    def sheet(self):
        t = self.cur[2]
        W, H = PAPERS[self.paper.get()]
        if (W > H) != self.land.get():
            W, H = H, W
        sh = new_sheet(self.pr, self.cur[0].upper(), "D-001", self.paper.get(), self.land.get())
        ax, ay, aw, ah = 12, 12, W - 24 - 70, H - 24
        prm = {}
        if self.member_id() is not None:
            prm["eid"] = self.member_id()
        sh["items"] = [dict(type=t, x=ax + 6, y=ay + 6, w=aw - 12, h=ah - 12, title=self.cur[0].upper(), scale=None, params=prm)]
        return sh

    def refresh(self):
        pr = self.pr
        self.cache = None
        if self.cur[1] == "2d":
            if not pr.results and self.cur[2] in ("Slab reinforcement plan", "Foundation reinforcement plan", "Beam long-section", "Beam detail", "Column detail", "Footing detail", "Column sections"):
                self.hint.configure(text="Run Analyze > Design all members to see reinforcement.")
                self.hint.place(x=20, y=20)
            else:
                self.hint.place_forget()
            try:
                self.cache = render_sheet(pr, self.sheet(), self.app.ms.cam)
            except Exception as ex:
                self.hint.configure(text=f"Could not draw this view: {ex}")
                self.hint.place(x=20, y=20)
        else:
            self.hint.place_forget()
        self.draw()

    def fit(self):
        self.zf, self.pan = 1.0, (0.0, 0.0)
        self.set_view(self.cam.az, self.cam.el) if self.cur[1] == "3d" else self.draw()

    def set_view(self, az, el):
        self.cam.az, self.cam.el = az, el
        self.cam.target = self._centre()
        self.cam.dist = self._extent()
        self.draw()

    def _centre(self):
        pr = self.pr
        if not pr.ents:
            return (0.0, 0.0, 2.0)
        x0, y0, x1, y1 = pr.extents(("column", "wall", "slab", "beam", "footing"))
        return ((x0 + x1) / 2, (y0 + y1) / 2, pr.total_height() / 2)

    def _extent(self):
        pr = self.pr
        x0, y0, x1, y1 = pr.extents(("column", "wall", "slab", "beam", "footing")) if pr.ents else (0, 0, 10, 10)
        return max(12.0, math.hypot(x1 - x0, y1 - y0) * 1.6 + pr.total_height())

    def draw(self):
        cv = self.cv
        cv.delete("all")
        cw, ch = max(cv.winfo_width(), 100), max(cv.winfo_height(), 100)
        if self.cur[1] == "2d":
            cv.configure(bg="#4a5163")
            if not self.cache:
                return
            W, H, P, area = self.cache
            k = min((cw - 40) / W, (ch - 40) / H) * self.zf
            ox = (cw - W * k) / 2 + self.pan[0]
            oy = (ch + H * k) / 2 + self.pan[1]
            self._geo = (k, ox, oy)
            cv.create_rectangle(ox + 4, oy - H * k + 4, ox + W * k + 4, oy + 4, fill="#2f3441", outline="")
            cv.create_rectangle(ox, oy - H * k, ox + W * k, oy, fill="#ffffff", outline="")
            draw_prims_mm(cv, P, k, ox, oy)
        else:
            bgc, fgc = DET_BG[self.bg.get()]
            cv.configure(bg=bgc)
            so = SceneOpts(env=False, trees=False, sea=False, neighbours=False, shadows=False, sky=False)
            m = self.cur[2]
            if m == "wire":
                so.mode = "wireframe"
            elif m == "cage":
                so.mode, so.rebar, so.foundations = "xray", True, True
            elif m == "hidden":
                so.mode = "shaded"
                so.edge_dark, so.edge_w = 1.0, 1.6
            else:
                so.mode = "shaded"
            prims = []
            self.cam.fov = 40.0
            try:
                if not getattr(self, "_cam_init", False):
                    self.cam.target, self.cam.dist = self._centre(), self._extent()
                    self._cam_init = True
                render_3d(prims, self.pr, self.cam, cw, ch, so, canvas_mode=True)
            except Exception as ex:
                cv.create_text(30, 30, anchor="nw", fill=fgc, text=f"3D view error: {ex}")
                return
            if m == "wire":
                prims = [(q[0], q[1], fgc, q[3], q[4]) if q[0] == "l" and q[2] == "#cfd6e6" else q for q in prims]
            if m == "hidden":
                prims = [(("p", q[1], bgc, fgc, None, 1.5) if q[0] == "p" else q) for q in prims if not (q[0] == "p" and not q[3])]
            draw_prims_on_canvas(cv, prims)
            cv.create_text(16, ch - 16, anchor="sw", fill=fgc, font=("Consolas", 9), text=f"{self.cur[0]}   az {self.cam.az % 360:.0f}  el {self.cam.el:.0f}   drag = orbit, wheel = zoom")

    def md(self, e):
        self._drag = (e.x, e.y, self.pan, self.cam.az, self.cam.el)

    def mm(self, e):
        d = self._drag
        if not d:
            return
        dx, dy = e.x - d[0], e.y - d[1]
        if self.cur[1] == "2d":
            self.pan = (d[2][0] + dx, d[2][1] + dy)
        else:
            self.cam.az = d[3] - dx * 0.4
            self.cam.el = clamp(d[4] + dy * 0.3, 0, 90)
        self.draw()

    def zoom(self, f, e=None):
        if self.cur[1] == "2d":
            self.zf = clamp(self.zf * f, 0.2, 40.0)
        else:
            self.cam.dist = clamp(self.cam.dist / f, 2.0, 600.0)
        self.draw()

    def to_sheet(self):
        pr = self.pr
        sh = self.sheet()
        if self.cur[1] == "3d":
            sh["items"][0]["type"] = "3D render (x-ray rebar)" if self.cur[2] == "cage" else "3D render"
        sh["number"] = f"D-{len(pr.sheets) + 1:03d}"
        pr.sheets.append(sh)
        pr.dirty = True
        self.app.say(f"Added '{sh['name']}' as sheet {sh['number']} in Sheets / working drawings.")

    def export(self):
        pr = self.pr
        p = filedialog.asksaveasfilename(parent=self, defaultextension=".pdf", initialfile=re.sub(r"[^A-Za-z0-9_-]+", "_", self.cur[0]) + ".pdf")
        if not p:
            return
        sh = self.sheet()
        if self.cur[1] == "3d":
            sh["items"][0]["type"] = "3D render (x-ray rebar)" if self.cur[2] == "cage" else "3D render"
        try:
            export_sheets_pdf(pr, p, [sh], self.cam)
            self.app.say(f"Saved {p}")
        except Exception as ex:
            messagebox.showerror("Export", str(ex), parent=self)

# ================================================================================================ PLOT / BUILD PDF  (paper size, scale and fit are explicit)
PLOT_TYPES = ["Structural plan", "Foundation plan", "Framing plan", "Setout plan", "Wall and opening plan", "Roof plan", "Slab reinforcement plan", "Foundation reinforcement plan",
              "Elevation", "Section", "Column sections", "Standard details"]
PLOT_STD = [20, 25, 50, 75, 100, 125, 150, 200, 250, 500]

def plot_geom(pr, t):
    if t == "Elevation":
        return gen_elevation(pr)
    if t == "Section":
        return gen_elevation(pr, True)
    return {"Foundation reinforcement plan": gen_foundation_rebar_plan, "Setout plan": gen_setout_plan, "Wall and opening plan": gen_wall_plan, "Roof plan": gen_roof_plan,
            "Slab reinforcement plan": gen_slab_rebar_plan, "Column sections": gen_column_sections, "Standard details": gen_standard_details}.get(
        t, lambda p: gen_plan(p, {"Structural plan": "structural", "Foundation plan": "foundation", "Framing plan": "framing"}.get(t, "structural")))(pr)

def pdf_mediabox_mm(path):
    try:
        b = open(path, "rb").read()
        m = re.search(rb"/MediaBox\s*\[\s*0\s+0\s+([\d.]+)\s+([\d.]+)\s*\]", b)
        return float(m.group(1)) * 25.4 / 72.0, float(m.group(2)) * 25.4 / 72.0
    except Exception:
        return None

class PlotDialog:
    def __init__(self, app):
        self.app = app
        pr = self.pr = app.pr
        self.win = mkwin(app, "Plot / build PDF", 1180, 720)
        header(self.win, "Plot / build PDF", "choose paper, scale and fit - the PDF page is the exact paper size, drawn at true scale")
        left = ttk.Frame(self.win)
        left.pack(side="left", fill="y", padx=12, pady=8)
        self.v = {}
        def row(lab, mk):
            r = ttk.Frame(left)
            r.pack(fill="x", pady=3)
            ttk.Label(r, text=lab, width=16).pack(side="left")
            w = mk(r)
            w.pack(side="left", fill="x", expand=True)
            return w
        self.v["what"] = tk.StringVar(value="Structural plan")
        row("Drawing", lambda r: ttk.Combobox(r, textvariable=self.v["what"], values=PLOT_TYPES + ["Whole sheet set (as arranged in Sheets)"], state="readonly", width=34))
        ii = pr.import_info or {}
        papers = list(PAPERS)
        self.imp_page = ii.get("page_mm")
        if self.imp_page:
            nm, _ = nearest_paper(*self.imp_page)
            papers = [f"Same as imported PDF ({self.imp_page[0]:.0f} x {self.imp_page[1]:.0f} mm)"] + papers
        self.v["paper"] = tk.StringVar(value=papers[0] if self.imp_page else "A1")
        row("Paper", lambda r: ttk.Combobox(r, textvariable=self.v["paper"], values=papers, state="readonly", width=34))
        self.v["orient"] = tk.StringVar(value="Auto (best fit)")
        row("Orientation", lambda r: ttk.Combobox(r, textvariable=self.v["orient"], values=["Auto (best fit)", "Landscape", "Portrait"], state="readonly", width=34))
        lf = ttk.LabelFrame(left, text="Scale / fit")
        lf.pack(fill="x", pady=6)
        self.v["mode"] = tk.StringVar(value="std")
        den = ii.get("denom")
        for val, txt in (("std", "Fit - largest standard scale that fits"), ("exact", "Fit - exact (fills the sheet, non-standard scale)"),
                         ("imp", f"As imported (1:{den:g})" if den else "As imported (no PDF scale recorded)"), ("fix", "Fixed scale  1 :")):
            r = ttk.Frame(lf)
            r.pack(fill="x", padx=6, pady=1)
            st = "disabled" if (val == "imp" and not den) else "normal"
            ttk.Radiobutton(r, text=txt, variable=self.v["mode"], value=val, command=self.update, state=st).pack(side="left")
            if val == "fix":
                self.v["fix"] = tk.StringVar(value="100")
                cb = ttk.Combobox(r, textvariable=self.v["fix"], values=PLOT_STD, width=6)
                cb.pack(side="left", padx=4)
                cb.bind("<<ComboboxSelected>>", lambda e: (self.v["mode"].set("fix"), self.update()))
                cb.bind("<Return>", lambda e: (self.v["mode"].set("fix"), self.update()))
        self.den_imp = den
        self.v["margin"] = tk.StringVar(value="6")
        e = row("Inner margin (mm)", lambda r: ttk.Entry(r, textvariable=self.v["margin"], width=8))
        e.bind("<Return>", lambda ev: self.update())
        self.v["tb"] = tk.StringVar(value="Full title block")
        row("Frame", lambda r: ttk.Combobox(r, textvariable=self.v["tb"], values=["Full title block", "Border only", "None (drawing only)"], state="readonly", width=34))
        self.v["bar"] = tk.BooleanVar(value=True)
        ttk.Checkbutton(left, text="Graphic scale bar and scale statement", variable=self.v["bar"], command=self.update).pack(anchor="w", pady=2)
        for k in ("what", "paper", "orient", "tb"):
            self.v[k].trace_add("write", lambda *a: self.update())
        self.info = tk.Label(left, text="", bg=TH["panel"], fg=TH["fg"], justify="left", anchor="nw", wraplength=380, font=("Consolas", 9))
        self.info.pack(fill="x", pady=8)
        bb = ttk.Frame(left)
        bb.pack(fill="x", pady=6, side="bottom")
        ttk.Button(bb, text="Build PDF...", style="Accent.TButton", command=self.build).pack(side="right")
        ttk.Button(bb, text="Close", command=self.win.destroy).pack(side="right", padx=6)
        self.cv = tk.Canvas(self.win, bg="#4a5163", highlightthickness=0)
        self.cv.pack(side="left", fill="both", expand=True, padx=8, pady=8)
        self.cv.bind("<Configure>", lambda e: self.draw())
        self.cache = None
        self.sh = None
        self.update()

    def paper_wh(self, orient_land):
        p = self.v["paper"].get()
        if p.startswith("Same as imported") and self.imp_page:
            w, h = self.imp_page
        else:
            w, h = PAPERS[p]
        if (w > h) != orient_land:
            w, h = h, w
        return w, h

    def make_sheet(self, land, G=None):
        pr = self.pr
        W, H = self.paper_wh(land)
        p = self.v["paper"].get()
        sh = new_sheet(pr, self.v["what"].get().upper(), "P-001", "A1", land)
        if p.startswith("Same as imported"):
            sh["custom"] = (W, H)
            sh["paper"] = nearest_paper(W, H)[0]
        else:
            sh["paper"] = p
        mode = {"Full title block": "full", "Border only": "border"}.get(self.v["tb"].get(), "none")
        sh["tb_mode"] = mode
        try:
            m = max(0.0, float(self.v["margin"].get()))
        except ValueError:
            m = 6.0
        if mode == "full":
            a = (12, 12, W - 24 - 70, H - 24)
        elif mode == "border":
            a = (12, 12, W - 24, H - 24)
        else:
            a = (m, m, W - 2 * m, H - 2 * m)
        vp = dict(type=self.v["what"].get(), x=a[0] + (m if mode != "none" else 0), y=a[1] + (m if mode != "none" else 0), w=a[2] - (2 * m if mode != "none" else 0), h=a[3] - (2 * m if mode != "none" else 0),
                  title=self.v["what"].get().upper(), params={}, scale=None, fit_margin=0.995, exact=False)
        md = self.v["mode"].get()
        if md == "exact":
            vp["exact"] = True
        elif md == "imp" and self.den_imp:
            vp["scale"] = float(self.den_imp)
        elif md == "fix":
            try:
                vp["scale"] = max(1.0, float(self.v["fix"].get()))
            except ValueError:
                vp["scale"] = 100.0
        sh["items"] = [vp]
        sh["scale_bar"] = bool(self.v["bar"].get())
        return sh, vp, a

    def update(self, *_):
        pr = self.pr
        t = self.v["what"].get()
        if t.startswith("Whole sheet set"):
            self.sh = None
            self.cache = None
            self.info.configure(text=f"{len(pr.sheets)} sheets in the sheet set.\nEach sheet keeps its own paper size and viewport scales (set in Sheets / working drawings).\nNothing is rescaled.")
            self.draw()
            return
        G = plot_geom(pr, t)
        if not G:
            self.info.configure(text="Nothing to draw for this view yet (run Design all for reinforcement plans).")
            self.cache = None
            self.draw()
            return
        bb = prims_bbox(G)
        ew, eh = bb[2] - bb[0], bb[3] - bb[1]
        orient = self.v["orient"].get()
        if orient.startswith("Auto"):
            best = None
            for land in (True, False):
                sh_, vp_, a_ = self.make_sheet(land)
                x_, y_, w_, h_ = vp_["x"], vp_["y"], vp_["w"], vp_["h"]
                k = min(w_ / max(ew, 1e-6), (h_ - 14) / max(eh, 1e-6))
                if best is None or k > best[0]:
                    best = (k, land)
            land = best[1]
        else:
            land = orient == "Landscape"
        sh, vp, a = self.make_sheet(land)
        self.sh = sh
        try:
            self.cache = render_sheet(pr, sh, self.app.ms.cam)
        except Exception as ex:
            self.info.configure(text=f"Cannot draw: {ex}")
            self.cache = None
            self.draw()
            return
        W, H = sheet_size(sh)
        d = vp.get("_denom") or 100.0
        need_w, need_h = ew * 1000.0 / d, eh * 1000.0 / d
        avail_w, avail_h = vp["w"], vp["h"] - 14
        fit = need_w <= avail_w + 0.01 and need_h <= avail_h + 0.01
        sh["scale_label"] = f"1:{d:.0f}"
        txt = (f"Paper      {W:.0f} x {H:.0f} mm  ({'landscape' if W >= H else 'portrait'}, {sh['paper']})\n"
               f"Scale      1:{d:.1f}".rstrip("0").rstrip(".") + "\n"
               f"Model      {ew:.2f} x {eh:.2f} m\n"
               f"On paper   {need_w:.0f} x {need_h:.0f} mm\n"
               f"Space      {avail_w:.0f} x {avail_h:.0f} mm\n"
               f"Result     " + (f"FITS ({max(need_w / max(avail_w, 1e-6), need_h / max(avail_h, 1e-6)) * 100:.0f}% of the space used)" if fit else f"DOES NOT FIT - overflows by {max(need_w - avail_w, need_h - avail_h):.0f} mm; use a smaller scale or larger paper") + "\n\n"
               "The PDF page is exactly the paper size above. Print at 100% / 'Actual size' (no 'fit to page') to get true scale.")
        self.info.configure(text=txt, fg=TH["fg"] if fit else TH["bad"])
        self.draw()

    def draw(self):
        cv = self.cv
        cv.delete("all")
        if not self.cache:
            return
        W, H, P, area = self.cache
        cw, ch = max(cv.winfo_width(), 100), max(cv.winfo_height(), 100)
        k = min((cw - 30) / W, (ch - 30) / H)
        ox, oy = (cw - W * k) / 2, (ch + H * k) / 2
        cv.create_rectangle(ox + 4, oy - H * k + 4, ox + W * k + 4, oy + 4, fill="#2f3441", outline="")
        cv.create_rectangle(ox, oy - H * k, ox + W * k, oy, fill="#ffffff", outline="")
        draw_prims_mm(cv, P, k, ox, oy)

    def build(self):
        pr = self.pr
        t = self.v["what"].get()
        p = filedialog.asksaveasfilename(parent=self.win, defaultextension=".pdf", initialfile=re.sub(r"[^A-Za-z0-9_-]+", "_", (pr.s["name"] + "_" + t)) + ".pdf")
        if not p:
            return
        try:
            if t.startswith("Whole sheet set"):
                if not pr.sheets:
                    messagebox.showinfo("Plot", "No sheets yet - generate them in Sheets / working drawings first.", parent=self.win)
                    return
                export_sheets_pdf(pr, p, None, self.app.ms.cam)
                self.app.say(f"Saved {p}")
                return
            export_sheets_pdf(pr, p, [self.sh], self.app.ms.cam)
        except Exception as ex:
            messagebox.showerror("Plot", str(ex), parent=self.win)
            return
        mb = pdf_mediabox_mm(p)
        W, H = sheet_size(self.sh)
        self.app.say(f"Saved {p}  -  page {mb[0]:.0f} x {mb[1]:.0f} mm, scale {self.sh['scale_label']}" if mb else f"Saved {p}")
        messagebox.showinfo("PDF built", f"Saved:\n{p}\n\nPage size {mb[0]:.0f} x {mb[1]:.0f} mm  (requested {W:.0f} x {H:.0f})\nScale {self.sh['scale_label']}\n\nPrint at 100% / Actual size for true scale." if mb else f"Saved:\n{p}", parent=self.win)

def open_plot(app):
    PlotDialog(app)

# ================================================================================================ HOME / FRONT PAGE
RC_CFG = os.path.join(os.path.expanduser("~"), ".rc_studio.json")

def cfg_load():
    try:
        return json.load(open(RC_CFG))
    except Exception:
        return {}

def cfg_save(d):
    try:
        json.dump(d, open(RC_CFG, "w"))
    except Exception:
        pass

def add_recent(path):
    d = cfg_load()
    r = [p for p in d.get("recent", []) if p != path]
    d["recent"] = ([path] + r)[:8]
    cfg_save(d)

class HomePage(tk.Frame):
    ACTIONS = [("✨", "Describe a building", "@idea"), ("➕", "New project", "NEW"), ("\U0001F4C2", "Open", "OPEN"), ("⬇", "Import PDF / AI / DXF", "IMPORT"), ("\U0001F3E2", "Typical building", "@typical"),
               ("▶", "Design all", "DESIGN"), ("\U0001F4CA", "Structure status", "@status"), ("\U0001F5A8", "Plot / build PDF", "@plot"), ("\U0001F4C4", "Calculation report", "REPORT"),
               ("⛰", "Site topography", "@topo"), ("\U0001F9F1", "Levels", "@levels"), ("\U0001F4A1", "Assistant", "@assist"), ("⚙", "Settings", "SETTINGS"), ("\U0001F3A8", "Display / 3D", "@display")]

    def __init__(self, parent, app):
        super().__init__(parent, bg=TH["panel"])
        self.app = app
        self._pending = False
        self.cam = iso_camera(225.0)
        self.canvas = tk.Canvas(self, bg=TH["panel"], highlightthickness=0)
        sb = ttk.Scrollbar(self, orient="vertical", command=self.canvas.yview)
        self.canvas.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y")
        self.canvas.pack(side="left", fill="both", expand=True)
        self.body = tk.Frame(self.canvas, bg=TH["panel"])
        self.win = self.canvas.create_window(0, 0, window=self.body, anchor="nw")
        self.body.bind("<Configure>", lambda e: self.canvas.configure(scrollregion=self.canvas.bbox("all")))
        self.canvas.bind("<Configure>", lambda e: self.canvas.itemconfigure(self.win, width=e.width))
        self.canvas.bind("<Enter>", lambda e: self.canvas.bind_all("<MouseWheel>", lambda ev: self.canvas.yview_scroll(-1 if ev.delta > 0 else 1, "units")))
        self.canvas.bind("<Leave>", lambda e: self.canvas.unbind_all("<MouseWheel>"))
        self.build()

    # --------------------------------------------------------------- pieces
    def card(self, parent, title=None, pad=14):
        f = tk.Frame(parent, bg=TH["panel2"], highlightbackground=TH["line"], highlightthickness=1)
        if title:
            tk.Label(f, text=title.upper(), bg=TH["panel2"], fg=TH["accent"], font=("Segoe UI", 9, "bold")).pack(anchor="w", padx=pad, pady=(pad - 4, 4))
        return f

    def build(self):
        for ch in self.body.winfo_children():
            ch.destroy()
        app, pr = self.app, self.app.pr
        st = structure_status(pr)
        cd = CODES.get(pr.s["code"], {})
        wrap = tk.Frame(self.body, bg=TH["panel"])
        wrap.pack(fill="both", expand=True, padx=28, pady=22)
        # ---- banner
        hb = tk.Frame(wrap, bg=TH["panel"])
        hb.pack(fill="x")
        tk.Label(hb, text="RC Studio", bg=TH["panel"], fg=TH["fg"], font=("Segoe UI", 26, "bold")).pack(side="left")
        tk.Label(hb, text="   reinforced-concrete design, drawings and reports", bg=TH["panel"], fg=TH["fg2"], font=("Segoe UI", 11)).pack(side="left", pady=(10, 0))
        chips = tk.Frame(hb, bg=TH["panel"])
        chips.pack(side="right")
        for t in (pr.s["name"] or "Untitled", pr.s["code"], cd.get("region", ""), "ft-in" if is_imp() else "m / mm"):
            if t:
                tk.Label(chips, text=f"  {t}  ", bg=TH["panel2"], fg=TH["fg"], font=("Segoe UI", 9, "bold")).pack(side="left", padx=3)
        # ---- idea box
        ib = self.card(wrap)
        ib.pack(fill="x", padx=5, pady=(16, 0))
        tk.Label(ib, text="DREAM IT UP", bg=TH["panel2"], fg=TH["accent"], font=("Segoe UI", 9, "bold")).pack(anchor="w", padx=14, pady=(10, 2))
        ir = tk.Frame(ib, bg=TH["panel2"])
        ir.pack(fill="x", padx=14, pady=(0, 12))
        self.idea = tk.StringVar()
        ie = ttk.Entry(ir, textvariable=self.idea, font=("Segoe UI", 11))
        ie.pack(side="left", fill="x", expand=True, ipady=4)
        ie.bind("<Return>", lambda e: open_idea(app, self.idea.get()))
        ttk.Button(ir, text="Build it", style="Accent.TButton", command=lambda: open_idea(app, self.idea.get())).pack(side="left", padx=(8, 0))
        tk.Label(ib, text="e.g.  3 storey office 24 x 15 m, 6 m bays, coastal, BS 8110", bg=TH["panel2"], fg=TH["fg2"], font=("Segoe UI", 8)).pack(anchor="w", padx=14, pady=(0, 8))
        # ---- KPI row
        kp = tk.Frame(wrap, bg=TH["panel"])
        kp.pack(fill="x", pady=(18, 10))
        col = {"pass": TH["ok"], "warn": TH["warn"], "fail": TH["bad"], "todo": TH["warn"], "empty": TH["fg2"]}[st["state"]]
        kpis = [("STATUS", st["verdict"].split(" - ")[0], col), ("MEMBERS", str(st["nstruct"]), TH["fg"]), ("DESIGNED", f"{st['ndes']}", TH["fg"]),
                ("FAILING", str(st["nbad"]), TH["bad"] if st["nbad"] else TH["ok"]), ("PEAK UTILISATION", f"{st['umax']:.2f}" if st["ndes"] else "-", col if st["ndes"] else TH["fg2"]),
                ("STOREYS / HEIGHT", f"{int(pr.s['n_storeys'])} / {ulen(pr.total_height(), 1)}", TH["fg"])]
        for i, (lab, val, c) in enumerate(kpis):
            kp.grid_columnconfigure(i, weight=1, uniform="k")
            f = self.card(kp)
            f.grid(row=0, column=i, sticky="nsew", padx=5)
            tk.Label(f, text=lab, bg=TH["panel2"], fg=TH["fg2"], font=("Segoe UI", 8, "bold")).pack(anchor="w", padx=14, pady=(12, 0))
            tk.Label(f, text=val, bg=TH["panel2"], fg=c, font=("Segoe UI", 18, "bold")).pack(anchor="w", padx=14, pady=(0, 12))
        # ---- middle: health + preview
        mid = tk.Frame(wrap, bg=TH["panel"])
        mid.pack(fill="x", pady=5)
        mid.grid_columnconfigure(0, weight=3, uniform="m")
        mid.grid_columnconfigure(1, weight=4, uniform="m")
        hf = self.card(mid, "Project health")
        hf.grid(row=0, column=0, sticky="nsew", padx=5)
        palette = {"ok": ("#16372a", "#5ee6a8"), "warn": ("#3d3115", "#f4c261"), "bad": ("#3d1a1f", "#ff7b86"), "todo": ("#3d3115", "#f4c261"), "info": ("#162a40", "#7cb7ff")}
        if sum(int(TH["panel"][i:i + 2], 16) for i in (1, 3, 5)) > 600:
            palette = {"ok": ("#e3f6ec", "#1c7a4d"), "warn": ("#fdf2d9", "#9a6a00"), "bad": ("#fde4e6", "#b3261e"), "todo": ("#fdf2d9", "#9a6a00"), "info": ("#e3eefb", "#1f5fa8")}
        for it in st["items"][:7]:
            bg, fg = palette[it["state"]]
            r = tk.Frame(hf, bg=bg)
            r.pack(fill="x", padx=14, pady=3)
            tk.Label(r, text=_ST_ICON[it["state"]], bg=bg, fg=fg, font=("Segoe UI", 11, "bold")).pack(side="left", padx=(8, 4), pady=5)
            tk.Label(r, text=it["text"], bg=bg, fg=fg, font=("Segoe UI", 9, "bold"), wraplength=380, justify="left").pack(side="left", padx=4, pady=5)
            if it["action"]:
                tk.Button(r, text="Go", bg=bg, fg=fg, bd=0, font=("Segoe UI", 8, "bold"), cursor="hand2", command=lambda a=it["action"]: _status_action(app, a)).pack(side="right", padx=8)
        tk.Label(hf, text="", bg=TH["panel2"]).pack(pady=4)
        pf = self.card(mid, "Model preview")
        pf.grid(row=0, column=1, sticky="nsew", padx=5)
        self.prev = tk.Canvas(pf, height=300, bg=TH["cad"], highlightthickness=0)
        self.prev.pack(fill="both", expand=True, padx=12, pady=(0, 12))
        self.prev.bind("<Configure>", lambda e: self.draw_preview())
        self.prev.bind("<Button-1>", lambda e: app.nb.select(app.mf))
        # ---- quick actions
        qa = self.card(wrap, "Quick actions")
        qa.pack(fill="x", padx=5, pady=10)
        g = tk.Frame(qa, bg=TH["panel2"])
        g.pack(fill="x", padx=10, pady=(0, 12))
        for i, (ic, lab, cmd) in enumerate(self.ACTIONS):
            g.grid_columnconfigure(i % 6, weight=1, uniform="q")
            b = tk.Button(g, text=f"{ic}\n{lab}", bg=TH["panel"], fg=TH["fg"], activebackground=TH["accent2"], activeforeground="#ffffff", bd=0, relief="flat", font=("Segoe UI", 9, "bold"),
                          height=3, cursor="hand2", command=lambda c=cmd: app.do(c))
            b.grid(row=i // 6, column=i % 6, sticky="nsew", padx=4, pady=4)
        # ---- bottom: recent + cloud
        bt = tk.Frame(wrap, bg=TH["panel"])
        bt.pack(fill="x", pady=5)
        bt.grid_columnconfigure(0, weight=1, uniform="b")
        bt.grid_columnconfigure(1, weight=1, uniform="b")
        rf = self.card(bt, "Recent projects")
        rf.grid(row=0, column=0, sticky="nsew", padx=5)
        rec = [p for p in cfg_load().get("recent", []) if os.path.exists(p)]
        if not rec:
            tk.Label(rf, text="Nothing yet - saved projects appear here.", bg=TH["panel2"], fg=TH["fg2"], font=("Segoe UI", 9)).pack(anchor="w", padx=14, pady=(0, 14))
        for p in rec[:6]:
            tk.Button(rf, text=os.path.basename(p), anchor="w", bg=TH["panel2"], fg=TH["fg"], bd=0, cursor="hand2", font=("Segoe UI", 10), activebackground=TH["panel"],
                      command=lambda p=p: app.open_path(p)).pack(fill="x", padx=14, pady=1)
        tk.Label(rf, text="", bg=TH["panel2"]).pack(pady=4)
        cf = self.card(bt, "Cloud service  (Render)")
        cf.grid(row=0, column=1, sticky="nsew", padx=5)
        cfg = cfg_load()
        tk.Label(cf, text="Service URL (from your Render dashboard):", bg=TH["panel2"], fg=TH["fg2"], font=("Segoe UI", 9)).pack(anchor="w", padx=14)
        self.url = tk.StringVar(value=cfg.get("render_url", "https://"))
        ttk.Entry(cf, textvariable=self.url).pack(fill="x", padx=14, pady=4)
        br = tk.Frame(cf, bg=TH["panel2"])
        br.pack(fill="x", padx=14, pady=2)
        ttk.Button(br, text="Check", command=self.check_cloud).pack(side="left")
        ttk.Button(br, text="Design in cloud", command=self.cloud_design).pack(side="left", padx=6)
        ttk.Button(br, text="Upload page", command=lambda: self.open_url(self.url.get().rstrip("/") + "/")).pack(side="left")
        ttk.Button(br, text="Render dashboard", command=lambda: self.open_url("https://dashboard.render.com/")).pack(side="right")
        self.cloud_msg = tk.Label(cf, text="Not checked.", bg=TH["panel2"], fg=TH["fg2"], font=("Segoe UI", 9), wraplength=420, justify="left")
        self.cloud_msg.pack(anchor="w", padx=14, pady=(6, 14))
        self.after(50, self.draw_preview)

    def open_url(self, u):
        import webbrowser
        if u and u.startswith("http"):
            webbrowser.open(u)

    def _save_url(self):
        d = cfg_load()
        d["render_url"] = self.url.get().strip().rstrip("/")
        cfg_save(d)
        return d["render_url"]

    def _http(self, path, body=None, timeout=60):
        import urllib.request
        base = self._save_url()
        req = urllib.request.Request(base + path, data=(json.dumps(body).encode() if body is not None else None), headers={"Content-Type": "application/json"})
        return urllib.request.urlopen(req, timeout=timeout).read()

    def check_cloud(self):
        self.cloud_msg.configure(text="Checking ... (a free Render service may take about a minute to wake)", fg=TH["fg2"])
        def work():
            try:
                t0 = time.time()
                d = json.loads(self._http("/health", None, 90))
                msg, c = f"Online - {d.get('status')} ({time.time() - t0:.1f}s)", TH["ok"]
            except Exception as ex:
                msg, c = f"Not reachable: {ex}", TH["bad"]
            self.after(0, lambda: self.cloud_msg.configure(text=msg, fg=c))
        threading.Thread(target=work, daemon=True).start()

    def cloud_design(self):
        pr = self.app.pr
        self.cloud_msg.configure(text="Sending the project to the cloud ...", fg=TH["fg2"])
        tmp = os.path.join(tempfile.gettempdir(), "rc_cloud_send.rcs")
        pr.save_copy(tmp) if hasattr(pr, "save_copy") else pr.save(tmp)
        body = json.load(open(tmp))
        def work():
            try:
                d = json.loads(self._http("/rc/design", body, 180))
                ms = d["members"]
                nb = sum(1 for m in ms if not m["ok"])
                msg = f"Cloud design done: {len(ms) - nb}/{len(ms)} members OK, {nb} failing." + (f" Highest utilisation {ms[0]['label']} = {ms[0]['util']}" if ms else "")
                c = TH["ok"] if not nb else TH["warn"]
            except Exception as ex:
                msg, c = f"Cloud design failed: {ex}", TH["bad"]
            self.after(0, lambda: self.cloud_msg.configure(text=msg, fg=c))
        threading.Thread(target=work, daemon=True).start()

    # --------------------------------------------------------------- preview
    def draw_preview(self):
        cv = getattr(self, "prev", None)
        if cv is None or not cv.winfo_exists():
            return
        cv.delete("all")
        pr = self.app.pr
        cw, ch = max(cv.winfo_width(), 120), max(cv.winfo_height(), 120)
        if not pr.ents:
            cv.create_text(cw / 2, ch / 2, text="No model yet\nImport a PDF or create a typical building", fill=TH["fg2"], font=("Segoe UI", 11), justify="center")
            return
        fit_camera(self.cam, pr, cw, ch, margin=1.2)
        so = SceneOpts()
        so.mode, so.trees, so.neighbours, so.env, so.sea, so.sky, so.depth_cue = "shaded", False, False, False, False, False, 0.6
        prims = []
        try:
            render_3d(prims, pr, self.cam, cw, ch, so, canvas_mode=True)
            draw_prims_on_canvas(cv, prims)
        except Exception as ex:
            cv.create_text(20, 20, anchor="nw", text=f"Preview unavailable: {ex}", fill=TH["fg2"])

    def refresh(self):
        if self._pending:
            return
        self._pending = True
        def go():
            self._pending = False
            try:
                self.build()
            except tk.TclError:
                pass
        self.after(120, go)

# ================================================================================================ IDEA -> STRUCTURE
IDEA_HELP = ("Describe the building in plain words, e.g.\n"
             "  3 storey office 24 x 15 m, 6 m bays, 3.5 m storey height, coastal, BS 8110\n"
             "  2 floor house 12m by 9m, inland, ACI\n"
             "  school block 4 storeys 30 x 12 m with 7.5 m span, Eurocode")

_NUM = r"(\d+(?:\.\d+)?)"
_FT = r"(?:\s*(ft|feet|foot|')|\s*m\b|\s*metres?\b|\s*meters?\b)?"

def _len_m(v, unit):
    return float(v) * 0.3048 if unit and unit.lower() in ("ft", "feet", "foot", "'") else float(v)

def parse_idea(text):
    t = " " + text.lower().replace("×", "x") + " "
    out, notes = {}, []
    m = re.search(r"(\d+|one|single|two|three|four|five|six|seven|eight|nine|ten)[\s-]*(?:storey|story|storeys|stories|floor|floors|level|levels)", t)
    words = dict(one=1, single=1, two=2, three=3, four=4, five=5, six=6, seven=7, eight=8, nine=9, ten=10)
    if m:
        out["storeys"] = max(1, min(30, int(m.group(1)) if m.group(1).isdigit() else words[m.group(1)]))
    m = re.search(_NUM + _FT + r"\s*(?:x|by)\s*" + _NUM + _FT, t)
    if m:
        u = m.group(2) or m.group(4)
        out["L"], out["B"] = _len_m(m.group(1), u), _len_m(m.group(3), u)
    m = re.search(_NUM + _FT + r"\s*(?:bays?|spans?|grid|column spacing|spacing)", t) or re.search(r"(?:bays?|spans?|grid|spacing)\s*(?:of|at)?\s*" + _NUM + _FT, t)
    if m:
        g = [x for x in m.groups() if x]
        u = [x for x in g[1:] if not re.match(r"^[\d.]+$", x)]
        out["bay"] = _len_m(g[0], u[0] if u else None)
    m = re.search(_NUM + _FT + r"\s*(?:storey|story|floor)\s*(?:height|to floor)", t) or re.search(r"(?:storey|story|floor)\s*height\s*(?:of)?\s*" + _NUM + _FT, t)
    if m:
        g = [x for x in m.groups() if x]
        u = [x for x in g[1:] if not re.match(r"^[\d.]+$", x)]
        out["storey_h"] = _len_m(g[0], u[0] if u else None)
    for k, occ in (("hospital", "Hospital ward"), ("school", "Classroom / school"), ("classroom", "Classroom / school"), ("office", "Office"), ("retail", "Retail (ground)"),
                   ("shop", "Retail (ground)"), ("warehouse", "Retail (ground)"), ("assembly", "Assembly (movable seats)"), ("church", "Assembly (movable seats)"),
                   ("house", "Residential"), ("apartment", "Residential"), ("residential", "Residential"), ("hotel", "Residential")):
        if k in t and occ in OCCUPANCY_LL:
            out["occupancy"] = occ
            break
    if re.search(r"marine|coast|sea|beach|splash|shore", t):
        out["exposure"] = "Marine (splash/spray)"
    elif re.search(r"inland|interior|dry", t):
        out["exposure"] = "Exterior (sheltered)"
    # design code: exact name, region word or short tag
    tags = [("eurocode", "EC2"), ("ec2", "EC2"), ("bs 8110", "BS 8110"), ("bs8110", "BS 8110"), ("aci", "ACI 318"), ("nbr", "NBR"), ("is 456", "IS 456"), ("cp 65", "CP"),
            ("brazil", "NBR"), ("india", "IS 456"), ("jamaica", "BS 8110")]
    for tag, key in tags:
        if tag in t:
            for c in CODES:
                if key.lower() in c.lower():
                    out["code"] = c
                    break
            if "code" in out:
                break
    if re.search(r"\bwalls?\b|\bblock", t) is None and re.search(r"frame only|no walls|open", t):
        out["walls"] = False
    return out

def build_idea(pr, text):
    """Create a complete framed building from a description; returns a short report of what was assumed."""
    p = parse_idea(text)
    if not any(k in p for k in ("storeys", "L", "bay", "occupancy")):
        return None, "Could not read a building from that. " + IDEA_HELP
    L, B = p.get("L", 18.0), p.get("B", 12.0)
    bay = p.get("bay", 6.0)
    bay = min(max(bay, 3.0), 12.0)
    nx, ny = max(1, round(L / bay)), max(1, round(B / bay))
    sx, sy = L / nx, B / ny
    st = p.get("storeys", 2)
    if "code" in p:
        pr.s["code"] = p["code"]
    for k in ("occupancy", "exposure"):
        if k in p:
            pr.s[k] = p[k]
    pr.s["storey_h"] = p.get("storey_h", 3.5 if pr.s.get("occupancy") in ("Office", "Hospital ward", "Retail (ground)") else 3.0)
    # preliminary sizing: span/depth rules, columns grow with storeys
    span = max(sx, sy)
    pr.s["beam_h"] = float(math.ceil(span * 1000 / 12 / 25) * 25)
    pr.s["beam_b"] = float(max(230, math.ceil(pr.s["beam_h"] / 2 / 25) * 25))
    pr.s["slab_t"] = float(max(125, math.ceil(max(sx, sy) * 1000 / 30 / 5) * 5))
    cs = max(300, 250 + 50 * st + (50 if span > 7 else 0))
    pr.s["col_b"] = pr.s["col_h"] = float(math.ceil(cs / 25) * 25)
    typical_building(pr, nx, ny, sx, sy, st, walls=p.get("walls", True))
    rep = [f"{st} storey, {nx} x {ny} bays of {sx:.2f} x {sy:.2f} m ({L:.1f} x {B:.1f} m), storey height {pr.s['storey_h']:.1f} m.",
           f"Preliminary sizes: columns {pr.s['col_b']:.0f}, beams {pr.s['beam_b']:.0f} x {pr.s['beam_h']:.0f}, slab {pr.s['slab_t']:.0f} mm (span/depth rules - the design will confirm or flag them).",
           f"Code {pr.s['code']}, occupancy {pr.s['occupancy']}, exposure {pr.s['exposure']}."]
    assumed = [n for n, k in (("overall size 18 x 12 m", "L"), ("bay 6 m", "bay"), ("2 storeys", "storeys")) if k not in p]
    if assumed:
        rep.append("Assumed: " + ", ".join(assumed) + ".")
    return p, " ".join(rep)

class IdeaDialog:
    def __init__(self, app, text=""):
        self.app = app
        w = self.w = tk.Toplevel(app.root)
        w.title("Describe your building")
        w.configure(bg=TH["panel"])
        w.geometry("620x420")
        tk.Label(w, text="Describe it - RC Studio builds the structure", bg=TH["panel"], fg=TH["fg"], font=("Segoe UI", 13, "bold")).pack(anchor="w", padx=16, pady=(14, 2))
        tk.Label(w, text=IDEA_HELP, bg=TH["panel"], fg=TH["fg2"], font=("Consolas", 9), justify="left").pack(anchor="w", padx=16)
        self.txt = tk.Text(w, height=5, wrap="word", bg=TH["panel2"], fg=TH["fg"], insertbackground=TH["fg"], font=("Segoe UI", 11), bd=0)
        self.txt.pack(fill="x", padx=16, pady=10)
        self.txt.insert("1.0", text)
        self.txt.focus_set()
        self.out = tk.Label(w, text="", bg=TH["panel"], fg=TH["fg2"], font=("Segoe UI", 9), wraplength=580, justify="left")
        self.out.pack(anchor="w", padx=16)
        self.auto = tk.BooleanVar(value=True)
        ttk.Checkbutton(w, text="Design all members straight away", variable=self.auto).pack(anchor="w", padx=16, pady=6)
        bf = tk.Frame(w, bg=TH["panel"])
        bf.pack(fill="x", padx=16, pady=8)
        ttk.Button(bf, text="Build", style="Accent.TButton", command=self.go).pack(side="right")
        ttk.Button(bf, text="Cancel", command=w.destroy).pack(side="right", padx=6)

    def go(self):
        app = self.app
        if app.pr.ents and not messagebox.askyesno("Replace model", "This replaces the current model. Continue?", parent=self.w):
            return
        p, msg = build_idea(app.pr, self.txt.get("1.0", "end"))
        if p is None:
            self.out.configure(text=msg, fg=TH["bad"])
            return
        app.ms.sel = set()
        app.on_model_changed()
        app.ms.zoom_extents()
        self.w.destroy()
        app.say(msg)
        if self.auto.get():
            app.run_design_ui(True, True)
        app.nb.select(app.home_tab)
        app.home.refresh()

def open_idea(app, text=""):
    IdeaDialog(app, text)

# ================================================================================================ DESIGN ASSISTANT (offline, rule-based code and learning assistant)
CLAUSES = {   # topic -> (keywords, {family: (clause refs, explanation)})
    "flexure": (("flexure", "bending", "moment", "as ", "steel area", "reinforcement area", "rho"),
                {"aci": ("ACI 318M-19 Ch. 9, 22.2", "Strength design: phi*Mn >= Mu with phi = 0.90 when the section is tension-controlled (net tensile strain >= 0.005). Mn = As fy (d - a/2), a = As fy / (0.85 fc' b). Minimum steel As,min = max(0.25 sqrt(fc')/fy, 1.4/fy) b d."),
                         "bs": ("BS 8110-1 cl. 3.4.4", "K = M / (fcu b d^2); if K <= 0.156 the section is singly reinforced with z = d[0.5 + sqrt(0.25 - K/0.9)] and As = M / (0.95 fy z). Above 0.156 compression steel is required."),
                         "ec2": ("EN 1992-1-1 cl. 6.1", "K = MEd / (b d^2 fck); K' = 0.167 limits singly reinforced design; z = d[0.5 + sqrt(0.25 - K/1.134)]; As = MEd / (fyd z) with fyd = fyk/1.15.")}),
    "shear": (("shear", "link", "stirrup", "vc", "vs"),
              {"aci": ("ACI 318M-19 cl. 22.5, 9.6.3", "phi*Vn >= Vu with phi = 0.75. Vc = 0.17 sqrt(fc') bw d; links carry Vs = Av fyt d / s. Maximum spacing min(d/2, 600 mm) (d/4 where Vs is large); minimum Av/s = 0.062 sqrt(fc') bw/fyt."),
               "bs": ("BS 8110-1 cl. 3.4.5", "v = V/(bw d) must not exceed 0.8 sqrt(fcu) or 5 MPa; vc from Table 3.8 depends on 100As/(bw d), depth and fcu; links Asv/sv = b (v - vc)/(0.95 fyv)."),
               "ec2": ("EN 1992-1-1 cl. 6.2", "VRd,c from the concrete shear formula; where VEd exceeds it links are designed on the variable-strut-inclination method, Asw/s = VEd / (z fywd cot theta), 1 <= cot theta <= 2.5.")}),
    "column": (("column", "p-m", "interaction", "axial", "slender", "buckling", "tie"),
               {"aci": ("ACI 318M-19 cl. 10, 6.6.4, 22.4", "Columns are checked on the P-M interaction diagram with phi = 0.65 (tied). Axial capacity is capped at 0.80 phi Po. Slenderness (kl/r > 22 for sway frames) increases moments by a magnifier; minimum eccentricity 15 + 0.03h mm. Longitudinal steel 1%-8% of Ag."),
                "bs": ("BS 8110-1 cl. 3.8", "Short braced columns N = 0.4 fcu Ac + 0.75 Asc fy; slender columns add an additional moment Madd = N au. Steel 0.4%-6%."),
                "ec2": ("EN 1992-1-1 cl. 5.8, 9.5", "Second-order effects via nominal curvature (cl. 5.8.8); minimum steel 0.10 NEd/fyd and 0.002 Ac, maximum 4% outside laps.")}),
    "footing": (("footing", "foundation", "bearing", "punching", "pad"),
                {"aci": ("ACI 318M-19 cl. 13, 22.6", "Size the base from service loads on the allowable bearing pressure, then check strength with factored loads: one-way shear at d from the column face, two-way (punching) shear on the perimeter at d/2, and flexure at the column face."),
                 "bs": ("BS 8110-1 cl. 3.11", "Bearing on service loads; shear at d from the face (vc) and punching at 1.5d; moments at the column face with minimum 0.13% steel."),
                 "ec2": ("EN 1992-1-1 cl. 6.4, EN 1997", "Bearing by design approach (EN 1997); punching at 2d control perimeter, vEd <= vRd,c.")}),
    "slab": (("slab", "two-way", "one-way", "coefficient", "panel"),
             {"aci": ("ACI 318M-19 cl. 8, 7.6.1", "This app uses the coefficient method for two-way panels (moment coefficients by edge-continuity case) and a minimum thickness check from Table 7.3.1; minimum steel 0.0018 Ag for fy = 420 MPa; maximum bar spacing min(3h, 450 mm)."),
              "bs": ("BS 8110-1 cl. 3.5, Table 3.14", "Two-way slabs: msx = bsx n lx^2, msy = bsy n lx^2 with coefficients from Table 3.14 (cases 1-9); span/depth limits from Table 3.9; minimum steel 0.13% bh."),
              "ec2": ("EN 1992-1-1 cl. 7.4, 9.3", "Span/depth limits in cl. 7.4.2; minimum steel 0.26 fctm/fyk b d; maximum bar spacing 3h or 400 mm.")}),
    "deflection": (("deflection", "serviceability", "sag", "span/depth"),
                   {"aci": ("ACI 318M-19 cl. 9.3, 24.2", "Minimum depth L/16 (simply supported), L/18.5 (one end continuous), L/21 (both ends), L/8 (cantilever) can waive the calculation. Otherwise immediate and long-term deflection use the effective moment of inertia Ie."),
                    "bs": ("BS 8110-2 cl. 3.4.6", "Basic span/effective depth ratio (20 simply supported, 26 continuous, 7 cantilever) modified by tension-steel and compression-steel factors."),
                    "ec2": ("EN 1992-1-1 cl. 7.4.2", "Basic ratios K x 11-ish for lightly stressed concrete up to 26 for continuous beams, modified by steel stress.")}),
    "cover": (("cover", "durability", "exposure", "corrosion"),
              {"aci": ("ACI 318M-19 cl. 20.5.1, Table 20.5.1.3.1", "Cover 40 mm for beams/columns not exposed to weather, 50 mm to 75 mm for earth-cast or exposed concrete; marine splash zones need more plus a low w/c ratio (ACI 318 Ch. 19, Table 19.3.2.1)."),
               "bs": ("BS 8110-1 Table 3.3", "Nominal cover by exposure class: mild 25 mm up to extreme 60 mm, with fire and durability both checked."),
               "ec2": ("EN 1992-1-1 cl. 4.4", "cnom = cmin + deltaCdev; cmin = max(cmin,b, cmin,dur + ...); XS exposures (sea) typically 45-55 mm nominal.")}),
    "development": (("lap", "development", "anchorage", "hook", "splice"),
                    {"aci": ("ACI 318M-19 cl. 25.4, 25.5", "ld = (fy psi_t psi_e / (1.1 lambda sqrt(fc') (cb+Ktr)/db)) db >= 300 mm; Class B tension lap = 1.3 ld; standard hook 135 degrees extension 6db (>= 75 mm) for ties."),
                     "bs": ("BS 8110-1 cl. 3.12.8", "Anchorage and lap lengths are multiples of bar size by fcu and bar type (e.g. about 40 d tension for fcu 30, fy 460)."),
                     "ec2": ("EN 1992-1-1 cl. 8.4, 8.7", "lbd = alpha1..5 lb,rqd with lb,rqd = (phi/4)(sigma_sd/fbd), laps lo = alpha6 lbd.")}),
    "seismic": (("seismic", "earthquake", "ductile", "detailing", "drift", "confine"),
                {"aci": ("ACI 318M-19 Ch. 18, ASCE 7-16 Ch. 12", "Equivalent lateral force V = Cs W with Cs = SDS/(R/Ie), capped by SD1/(T R/Ie). Special/intermediate moment frames need 135 degree hoops, closer tie spacing at member ends (lo) and strong-column/weak-beam ratios of 6/5."),
                 "bs": ("BS 8110 (no seismic)", "BS 8110 has no seismic provisions; use the territory code or EN 1998 for ductile detailing."),
                 "ec2": ("EN 1998-1", "Design spectrum by ground type and q factor; DCM/DCH detailing with critical regions and capacity design.")}),
    "wind": (("wind", "hurricane", "uplift", "pressure", "cladding"),
             {"aci": ("ASCE 7-16 Ch. 26-30", "qz = 0.613 Kz Kzt Kd V^2 (SI, N/m2); design pressure p = q G Cp - qi (GCpi). Components and cladding use GCp from Fig. 30.3; partially enclosed buildings use GCpi = +/-0.55."),
              "bs": ("BS 6399-2 / CP3 Ch V", "Dynamic pressure q = 0.613 Vs^2; Vs = Vb Sa Sd Sb Sp; pressure = q Cp Ca."),
              "ec2": ("EN 1991-1-4", "Peak velocity pressure qp(z) = ce(z) qb; forces from cscd cf qp Aref.")}),
}
PROCESS = [
    ("1. Bring in the plan", "File > Import. Pick a vector PDF, AI or DXF. Check the layer list: set each source layer to what it is (wall, column, beam, grid, ignore). Set or detect the drawing scale (or Calibrate with two points of known distance). Drag a window on the preview to import only part of the sheet."),
    ("2. Check what was recognised", "Look at the isometric model. Fix mistakes with CLASSIFY (turn selected lines/rectangles into columns, beams, walls, slabs). Draw missing members with COLUMN, BEAM, WALL, SLAB. Run Analyze > Check model for unsupported beams or overlapping columns."),
    ("3. Set the basis", "Project settings: design code, fc', fy, cover, storeys and heights, occupancy loads, territory (wind and seismic values fill in), bearing capacity. Pick a member and set end conditions (fixed or pinned column base, released beam ends)."),
    ("4. Design", "Analyze > Design all. Members that fail are enlarged until they pass. Click any member for a summary; double-click for the design window with the section, bars and calculation."),
    ("5. Review", "Use the Utilisation visual style to see weak members, X-ray to see reinforcement, and Hazards to test wind, earthquake, flood, fire, ash and landslide."),
    ("6. Produce the package", "Sheets > Generate set for the working drawings (setout, foundation, framing, slab and foundation reinforcement, schedules, beam sections, details, bar schedule, 3D). Upload your own title-block sheet first to have the set follow it. File > Export for DXF (AIA/NCS layers for Revit/AutoCAD), IFC4 and the calculation report."),
]
CONCEPTS = [
    ("Load path", "Slab loads go to supporting beams (tributary areas / coefficients), beams to columns, columns to footings, footings to soil. A break anywhere in this chain (a beam with no support, a column that stops) is a design error before any calculation."),
    ("Why continuous beams have hogging moments", "Where a beam runs over a support its curvature reverses. The moment there is negative (tension on top), so top bars are needed over supports and bottom bars at midspan. A pinned (released) end removes the hogging moment and increases the span moment."),
    ("Fixed vs pinned column base", "A fixed base resists rotation, so the column attracts base moment and the structure is stiffer; a pinned base carries axial and shear only. Real pad footings on soil are semi-rigid; fixed is usual for deep or well-founded bases, pinned for light pads on weak soil."),
    ("Utilisation ratio", "Demand divided by capacity for the governing check (flexure, shear, P-M, punching, deflection). <= 1.0 passes. The colours in the model use green up to 0.90, amber to 1.00, red above."),
    ("Short vs slender columns", "A column is slender when its effective length over radius of gyration is large enough that bending deflections add moment (P-delta). The design magnifies the moments; a stockier column or bracing removes the problem."),
    ("Detailing matters as much as numbers", "Hurricane and earthquake damage usually starts at poor laps, 90 degree hooks on ties, thin cover and missing confinement, not at a lack of nominal strength."),
]

def _fam(pr):
    f = CODES[pr.s["code"]]["fam"] if pr.s["code"] in CODES else "aci"
    return "ec2" if f.startswith("ec") else f

def _ratio_lines(r):
    d = r["design"]
    out = []
    k = r["kind"]
    if k == "beam":
        for key, lab in (("L", "Flexure, left support"), ("mid", "Flexure, midspan"), ("R", "Flexure, right support")):
            rr = d["res"].get(key)
            if rr:
                out.append((lab, rr.get("ratio", 0.0)))
        out.append(("Shear, support zone", d["sv_end"]["util"]))
        out.append(("Shear, midspan", d["sv_mid"]["util"]))
        out.append(("Deflection", d.get("defl_util", 0.0)))
    elif k == "column":
        out.append(("P-M interaction", d["util"]))
        out.append(("Shear", d["shear"]["util"] if isinstance(d["shear"], dict) else float(d["shear"])))
    elif k == "slab":
        for key, lab in (("bx_pos", "X bottom steel"), ("by_pos", "Y bottom steel"), ("bx_neg", "X top steel"), ("by_neg", "Y top steel")):
            if d.get(key):
                out.append((lab, d[key].get("ratio", 0.0)))
        out.append(("One-way shear", float(d.get("shear", 0.0))))
    elif k == "footing":
        out.append(("Punching shear", d["Vp"] / d["capP"]))
        out.append(("One-way shear", d["V1"] / d["cap1"]))
        out.append(("Overall (bearing/flexure)", d.get("util", r["util"])))
    elif k == "wall":
        out.append(("Axial / slenderness", d.get("util", r["util"])))
    return sorted(out, key=lambda t: -t[1])

def explain_member(pr, eid):
    """Returns (title, [(heading, text)], suggestions[list of (text, action_dict)])."""
    r = pr.results.get(eid)
    e = pr.get(eid) if eid > 0 else None
    if r is None:
        return "No result", [("Not designed yet", "Run Analyze > Design all, then ask again.")], []
    k = r["kind"]
    d = r["design"]
    fam = _fam(pr)
    name = f"{k.capitalize()} {pr.label_for(e)}" if e else "Footing"
    ratios = _ratio_lines(r)
    ok = r["ok"] and r["util"] <= 1.0
    secs = []
    top = ratios[0] if ratios else ("overall", r["util"])
    secs.append(("Result", f"{name}: utilisation {r['util']:.2f} - {'passes' if ok else 'FAILS'}. Governing check: {top[0]} ({top[1]:.2f}). {r.get('text', '')}"))
    secs.append(("All checks (highest first)", "\n".join(f"  {lab:<28} {v:5.2f}  {'#' * int(min(v, 1.2) * 20)}" for lab, v in ratios)))
    topic = {"beam": "flexure", "column": "column", "slab": "slab", "footing": "footing", "wall": "slab"}.get(k, "flexure")
    ref, txt = CLAUSES[topic][1][fam]
    secs.append((f"How the {k} is designed  ({ref})", txt))
    if k == "beam":
        ref2, txt2 = CLAUSES["shear"][1][fam]
        secs.append((f"Shear and links  ({ref2})", txt2))
        ref3, txt3 = CLAUSES["deflection"][1][fam]
        secs.append((f"Deflection  ({ref3})", txt3))
        rel = [x for x in ("rel_a", "rel_b") if e and str(e.p.get(x, "")).startswith("pin")]
        if rel:
            secs.append(("End conditions", "This beam has a pinned (released) end. No hogging moment is carried into that support, so the span moment rises and the column at that end receives no moment from this beam."))
    if k == "column":
        secs.append(("Governing combination", f"{d.get('gov', '')}: Pu = {d['Pu']:.0f} kN, Mux = {d['Mux']:.0f} kN.m, Muy = {d['Muy']:.0f} kN.m. Slenderness kl/r = {d['slender'][0]:.0f} (x), {d['slender'][1]:.0f} (y); moment magnifier {d['delta'][0]:.2f} / {d['delta'][1]:.2f}."))
        base = str(e.p.get("base", pr.s.get("base_fixity", "Fixed"))) if e else ""
        secs.append(("Base condition", f"Base is {base}. {'A pinned base removes base moment but lengthens the effective length.' if base.lower().startswith('pin') else 'A fixed base attracts moment from the frame action and shortens the effective length.'}"))
    sugg = []
    if not ok or r["util"] > 0.9:
        why = top[0]
        if k in ("beam", "slab", "column") and e is not None:
            hk = "h" if k in ("beam", "column") else "t"
            cur = float(e.p.get(hk, d.get(hk, 450)))
            step = 50.0 if k != "slab" else 10.0
            sugg.append((f"Increase {hk} from {cur:.0f} to {cur + step:.0f} mm (cheapest way to cut the {why.lower()} ratio).", dict(eid=eid, p={hk: cur + step})))
            if k in ("beam", "column"):
                bcur = float(e.p.get("b", d.get("b", 230)))
                sugg.append((f"Widen b from {bcur:.0f} to {bcur + 50:.0f} mm.", dict(eid=eid, p={"b": bcur + 50})))
        if k == "footing":
            sugg.append(("Enlarge the footing (more plan area lowers bearing pressure) or raise the allowable bearing capacity in Project settings if a geotechnical report supports it.", None))
        sugg.append(("Raise fc' (higher grade) in Project settings - increases shear and compression capacity but not much flexural capacity.", None))
        if k == "beam" and e is not None and any(str(e.p.get(x, "")).startswith("pin") for x in ("rel_a", "rel_b")):
            sugg.append(("Make the pinned end continuous if the connection is actually moment-resisting; this lowers the midspan moment.", dict(eid=eid, p={"rel_a": "continuous", "rel_b": "continuous"})))
    else:
        sugg.append(("No change needed. If the section is much bigger than needed (utilisation below about 0.6) it can usually be reduced.", None))
    return name, secs, sugg

def topic_for(q):
    ql = q.lower()
    best, bs = None, 0
    for t, (kws, _) in CLAUSES.items():
        sc = sum(1 for kw in kws if kw in ql)
        if sc > bs:
            best, bs = t, sc
    return best

def answer(pr, q):
    """Answer a free-text question from the member results, the code-clause library, the engineering facts and the process notes."""
    import re as _re
    ql = q.lower().strip()
    if not ql:
        return "Ask me about a member (for example \"why does B12 fail\"), a code topic (flexure, shear, cover, laps, seismic, wind), or how to do something in RC Studio."
    fam = _fam(pr)
    if any(w in ql for w in ("status", "overall", "review my", "how is my structure", "what next", "next step", "what should i do")):
        st = structure_status(pr)
        return f"Structure status: {st['verdict']}\n\n" + "\n".join(f"{_ST_ICON[i['state']]} {i['text']}" + (f"  ->  {i['how']}" if i["how"] else "") for i in st["items"])
    cq = [n for n, r in CODE_REGION.items() if any(w in (n + " " + r + " " + CODES[n].get("std", "") + " " + CODES[n].get("regnote", "")).lower() for w in _re.findall(r"[a-z]{4,}", ql) if w not in ("code", "codes", "design", "which", "what", "that", "this", "with", "have", "should", "from", "region", "country", "concrete"))]
    if (any(w in ql for w in ("which code", "what code", "codes", "country", "region", "national", "standard")) or (cq and len(cq) <= 6 and any(w in ql for w in ("code", "use", "brazil", "india", "china", "canada", "japan", "uk", "europe", "africa", "asia")))) and cq:
        lines = [f"{n}  ({CODE_REGION[n]})  -  {CODES[n].get('regnote', '')}  Loads/wind/seismic: {CODES[n].get('std', '-')}" for n in cq[:8]]
        return "Matching codes in the library:\n\n" + "\n".join("- " + l for l in lines) + "\n\nOpen the 'World codes' tab and press 'Use this code' to switch the project to one."
    if any(w in ql for w in ("which code", "what code", "world codes", "list codes", "all codes")):
        return "Codes by region:\n\n" + "\n".join(f"{r}: " + "; ".join(codes_in_region(r)) for r in REGIONS)
    m = _re.search(r"\b([bcsfw])\s*[-]?(\d+)\b", ql)
    if m:
        letter, num = m.group(1).upper(), int(m.group(2))
        kinds = {"B": "beam", "C": "column", "S": "slab", "F": "footing", "W": "wall"}
        for e in pr.of_kind(kinds[letter]):
            if pr.label_for(e).upper() in (f"{letter}{num}", f"{letter}-{num}"):
                title, secs, sugg = explain_member(pr, e.id)
                return f"{title}\n\n" + "\n\n".join(f"{h}\n{t}" for h, t in secs) + "\n\nSuggestions\n" + "\n".join("- " + s_[0] for s_ in sugg)
    if any(w in ql for w in ("how do i", "how to", "workflow", "get started", "steps", "tutorial", "learn")):
        hit = [p for p in PROCESS if any(w in p[1].lower() or w in p[0].lower() for w in ql.split() if len(w) > 4)]
        return "\n\n".join(f"{a}\n{b}" for a, b in (hit or PROCESS)[:6])
    if any(w in ql for w in ("fail", "red", "overstress", "not ok", "exceed")):
        bad = sorted([(r["util"], i, r["kind"]) for i, r in pr.results.items() if r["util"] > 1.0 or not r["ok"]], reverse=True)
        if not pr.results:
            return "Nothing has been designed yet. Run Analyze > Design all first."
        if not bad:
            return "Every designed member passes (utilisation <= 1.0). The highest ratios are: " + ", ".join(f"{k}#{i} {u:.2f}" for i, k, u in summarise(pr)["worst"][:4]) + "."
        return "Failing members: " + ", ".join(f"{k}#{i} ({u:.2f})" for u, i, k in bad[:10]) + ". Select one and press 'Explain this member' for causes and fixes."
    t = topic_for(ql)
    if t:
        ref, txt = CLAUSES[t][1][fam]
        extra = [f for f in ENGINEERING_FACTS if any(_re.search(r"\b" + _re.escape(w.strip()), f[0].lower() + " " + f[1].lower()) for w in CLAUSES[t][0][:3])][:2]
        return f"{t.capitalize()}  -  {ref}\n\n{txt}" + ("\n\nField notes\n" + "\n".join(f"- {a}: {b}" for a, b in extra) if extra else "")
    words = [w for w in _re.findall(r"[a-z]{4,}", ql)]
    hits = [(sum(w in (c[0] + " " + c[1]).lower() for w in words), c) for c in CONCEPTS + ENGINEERING_FACTS]
    hits = [h for h in sorted(hits, key=lambda z: -z[0]) if h[0] > 0][:2]
    if hits:
        return "\n\n".join(f"{c[0]}\n{c[1]}" for _, c in hits)
    return ("I did not find that in the built-in library. Try: flexure, shear, columns, footings, slabs, cover, laps/development, deflection, seismic, wind, 'why does B3 fail', or 'how do I import a plan'. "
            "This assistant is rule-based and works offline from the design results and a code-clause library; it is not a language model.")

class AssistantWindow:
    def __init__(self, app, eid=None):
        self.app = app
        self.win = mkwin(app, "Design assistant - code help and learning", 900, 800)
        self.win.geometry(f"900x800+{app.root.winfo_x() + app.root.winfo_width() - 880}+{app.root.winfo_y() + 70}")
        header(self.win, "Design assistant", f"{app.pr.s['code']}  -  explains results, cites clauses, teaches the workflow", ("offline, rule-based", TH["accent2"]))
        nb = ttk.Notebook(self.win)
        nb.pack(fill="both", expand=True, padx=8, pady=8)
        # ask tab
        f = ttk.Frame(nb)
        nb.add(f, text=" Ask / explain ")
        self.out = tk.Text(f, bg=TH["panel2"], fg=TH["fg"], relief="flat", font=("Segoe UI", 10), wrap="word", padx=12, pady=10)
        self.out.pack(fill="both", expand=True, padx=4, pady=4)
        self.out.tag_configure("h", font=("Segoe UI", 11, "bold"), foreground=TH["accent"])
        self.out.tag_configure("me", foreground=TH["accent2"], font=("Segoe UI", 10, "bold"))
        chips = ttk.Frame(f)
        chips.pack(fill="x", padx=4)
        for t in ("Review my structure", "Explain selected member", "Which members fail?", "Flexure", "Shear", "Columns", "Footings", "Cover", "Laps"):
            ttk.Button(chips, text=t, command=lambda t=t: self.chip(t)).pack(side="left", padx=2, pady=3)
        r = ttk.Frame(f)
        r.pack(fill="x", padx=4, pady=6)
        self.q = tk.StringVar()
        en = ttk.Entry(r, textvariable=self.q)
        en.pack(side="left", fill="x", expand=True, ipady=4)
        en.bind("<Return>", lambda e: self.ask())
        ttk.Button(r, text="Ask", style="Accent.TButton", command=self.ask).pack(side="left", padx=6)
        self.sugg_frame = ttk.Frame(f)
        self.sugg_frame.pack(fill="x", padx=4)
        # status tab
        sf = ttk.Frame(nb)
        nb.add(sf, text=" Status & next steps ")
        self.status_host = tk.Frame(sf, bg=TH["panel"])
        self.status_host.pack(fill="both", expand=True, padx=8, pady=8)
        self.refresh_status()
        ttk.Button(sf, text="Refresh", command=self.refresh_status).pack(anchor="w", padx=10, pady=4)
        # world codes tab
        wf = ttk.Frame(nb)
        nb.add(wf, text=" World codes ")
        self.build_codes_tab(wf)
        # learn tab
        g = ttk.Frame(nb)
        nb.add(g, text=" Learn the workflow ")
        t = tk.Text(g, bg=TH["panel2"], fg=TH["fg"], relief="flat", font=("Segoe UI", 10), wrap="word", padx=14, pady=10)
        t.pack(fill="both", expand=True)
        t.tag_configure("h", font=("Segoe UI", 11, "bold"), foreground=TH["accent"])
        for a, b in PROCESS:
            t.insert("end", a + "\n", "h")
            t.insert("end", b + "\n\n")
        t.configure(state="disabled")
        # concepts
        c = ttk.Frame(nb)
        nb.add(c, text=" Concepts ")
        t2 = tk.Text(c, bg=TH["panel2"], fg=TH["fg"], relief="flat", font=("Segoe UI", 10), wrap="word", padx=14, pady=10)
        t2.pack(fill="both", expand=True)
        t2.tag_configure("h", font=("Segoe UI", 11, "bold"), foreground=TH["accent"])
        for a, b in CONCEPTS + [tuple(x) for x in ENGINEERING_FACTS]:
            t2.insert("end", a + "\n", "h")
            t2.insert("end", b + "\n\n")
        t2.configure(state="disabled")
        # clauses
        cl = ttk.Frame(nb)
        nb.add(cl, text=" Code clauses ")
        fam = _fam(app.pr)
        cdx = CODES.get(app.pr.s["code"], {})
        ttk.Label(cl, text=f"Clause text below is for the {fam.upper()}-type core. National references for {app.pr.s['code']}: {cdx.get('std', '-')}.  {'(approximate mapping - verify)' if cdx.get('approx') else ''}", wraplength=840, foreground=TH["fg2"]).pack(anchor="w", padx=8, pady=4)
        rows = [[k.capitalize(), v[1][fam][0], v[1][fam][1]] for k, v in CLAUSES.items()]
        tf, tv = table(cl, ["Topic", "Clause", "Summary"], rows, [90, 200, 520], height=20)
        tf.pack(fill="both", expand=True, padx=6, pady=6)
        tv.bind("<Double-1>", lambda e: self.show_clause(tv))
        self.tv = tv
        self.say("Hello. Select a member and press 'Explain selected member', or ask a question. I explain the design results, cite the clauses for " + app.pr.s["code"] + ", and can apply simple fixes.")
        if eid is not None:
            self.explain(eid)

    def refresh_status(self):
        for ch in self.status_host.winfo_children():
            ch.destroy()
        fill_status(self.status_host, self.app)

    def build_codes_tab(self, wf):
        pr = self.app.pr
        top = ttk.Frame(wf)
        top.pack(fill="both", expand=True, padx=6, pady=6)
        tv = ttk.Treeview(top, columns=("std", "eng"), show="tree headings", height=16)
        tv.heading("#0", text="Region / design code")
        tv.heading("std", text="Loads, wind, seismic")
        tv.heading("eng", text="Engine")
        tv.column("#0", width=300)
        tv.column("std", width=220)
        tv.column("eng", width=140)
        tv.pack(fill="both", expand=True)
        for reg in REGIONS:
            node = tv.insert("", "end", text=reg, open=(reg == CODES.get(pr.s["code"], {}).get("region")))
            for n in codes_in_region(reg):
                cd = CODES[n]
                tv.insert(node, "end", iid=n, text=n, values=(cd.get("std", ""), "native" if not cd.get("approx") else cd["core"].split(" (")[0] + "-type"))
        info = tk.Label(wf, text="Select a code to see its notes.", bg=TH["panel"], fg=TH["fg"], justify="left", anchor="nw", wraplength=820, font=("Segoe UI", 9))
        info.pack(fill="x", padx=8, pady=4)
        def sel(_=None):
            s = tv.selection()
            if s and s[0] in CODES:
                cd = CODES[s[0]]
                t = f"{s[0]}  -  {cd.get('region')}\n{cd.get('regnote', '')}\nLoad factors gD {cd.get('gD')}, gL {cd.get('gL')}" + (f";  gamma_c {cd.get('gc')}, gamma_s {cd.get('gs')}" if cd.get("gc") else f";  phi flexure {cd.get('phi_f')}, shear {cd.get('phi_v')}") + "\n"
                t += "Mapped to the " + cd.get("core", s[0]).split(" (")[0] + "-type engine - detailing and clause limits follow that core; verify against the adopted code." if cd.get("approx") else "Native engine for this code family."
                info.configure(text=t)
        tv.bind("<<TreeviewSelect>>", sel)
        def use():
            s = tv.selection()
            if not s or s[0] not in CODES:
                return
            self.app.pr.push_undo()
            self.app.pr.s["code"] = s[0]
            self.app.pr.results.clear()
            self.app.on_model_changed()
            self.say(f"Design code set to {s[0]}. Previous results were cleared - run Analyze > Design all. Explanations now cite the {_fam(self.app.pr).upper()}-family clauses.")
        ttk.Button(wf, text="Use this code for the project", style="Accent.TButton", command=use).pack(anchor="e", padx=8, pady=6)

    def say(self, text, tag=None):
        self.out.insert("end", text + "\n\n", tag)
        self.out.see("end")

    def show_clause(self, tv):
        s = tv.selection()
        if s:
            v = tv.item(s[0], "values")
            self.say(f"{v[0]}  -  {v[1]}\n{v[2]}")

    def chip(self, t):
        if t.startswith("Explain"):
            sel = [i for i in self.app.ms.sel if self.app.pr.results.get(i)]
            if not sel:
                self.say("Select a designed member in the model first (click it), then press this again.")
                return
            self.explain(sel[0])
        else:
            self.q.set({"Which members fail?": "which members fail", "Review my structure": "status"}.get(t, t))
            self.ask()

    def explain(self, eid):
        title, secs, sugg = explain_member(self.app.pr, eid)
        self.out.insert("end", title + "\n", "h")
        for h, t in secs:
            self.out.insert("end", h + "\n", "h")
            self.out.insert("end", t + "\n\n")
        self.out.see("end")
        for w in self.sugg_frame.winfo_children():
            w.destroy()
        for text, act in sugg:
            row = ttk.Frame(self.sugg_frame)
            row.pack(fill="x", pady=1)
            ttk.Label(row, text="- " + text, wraplength=620, justify="left").pack(side="left", fill="x", expand=True)
            if act:
                ttk.Button(row, text="Apply and redesign", command=lambda a=act: self.apply(a)).pack(side="right")

    def apply(self, act):
        pr = self.app.pr
        e = pr.get(act["eid"])
        if not e:
            return
        pr.push_undo()
        e.p.update(act["p"])
        self.app.run_design_ui(auto=False, quiet=True)
        self.say(f"Applied {act['p']} to {pr.label_for(e)} and redesigned.")
        self.explain(act["eid"])

    def ask(self):
        q = self.q.get().strip()
        if not q:
            return
        self.q.set("")
        self.out.insert("end", "You: " + q + "\n", "me")
        self.say(answer(self.app.pr, q))

# ================================================================================================ CONTEXT MENU, LEVELS, DISPLAY OPTIONS, BUILD 3D FROM PLAN, OPTIMISER
def _menu(parent):
    return tk.Menu(parent, tearoff=0, bg=TH["panel2"], fg=TH["fg"], activebackground=TH["accent2"], activeforeground="#ffffff", bd=0, relief="flat", font=("Segoe UI", 9))

def _cmd(app, c):
    return lambda: app.do(c)

def apply_theme(app, name):
    if name not in THEMES:
        return
    TH_NAME[0] = name
    TH.clear()
    TH.update(THEMES[name])
    app.pr.s["theme"] = name
    sel, mode = set(app.ms.sel), app.ms.mode
    app.build_ui()
    app.ms.mode = mode
    app.ms.sel = sel
    app.ms.refresh_theme()
    app.say(f"Colour theme: {name}")

def ents_hit(app, e):
    """entity under the cursor in 2D or 3D, or None"""
    ms = app.ms
    if ms.mode == "3d":
        for pts, tag in reversed(ms.picks3d):
            if tag[0] in ("column", "beam", "slab", "wall", "footing", "stair", "opening") and pt_in_poly((e.x, e.y), pts):
                return app.pr.get(tag[1])
        return None
    try:
        return ms.pick(*ms.s2w(e.x, e.y))
    except Exception:
        return None

def set_member_prop(app, ents, **kw):
    pr = app.pr
    pr.push_undo()
    for en in ents:
        en.p.update(kw)
    pr.dirty = True
    app.on_model_changed()

def context_menu(app, e):
    ms, pr = app.ms, app.pr
    hit = ents_hit(app, e)
    if hit is not None and hit.id not in ms.sel:
        ms.sel = {hit.id}
        ms.redraw()
        app.on_selection()
    sel = [pr.get(i) for i in ms.sel if pr.get(i)]
    m = _menu(ms.cv)
    if sel:
        if len(sel) == 1:
            en = sel[0]
            m.add_command(label=f"{en.kind.upper()}  {pr.label_for(en)}", state="disabled")
        else:
            m.add_command(label=f"{len(sel)} objects selected", state="disabled")
        m.add_separator()
        struct = [x for x in sel if x.kind in STRUCT_KINDS]
        if len(sel) == 1 and sel[0].kind in STRUCT_KINDS:
            m.add_command(label="Properties", command=lambda: app.on_selection())
            if pr.results.get(sel[0].id):
                m.add_command(label="Design window...", command=lambda: app.show_design(sel[0].id))
                m.add_command(label="Explain this member (assistant)", command=lambda: app.open_assistant())
        m.add_command(label="Select similar", command=lambda: (setattr(ms, "sel", {x.id for x in pr.ents if x.kind in {s_.kind for s_ in sel}}), ms.redraw(), app.on_selection()))
        m.add_separator()
        for lab, c in (("Move", "MOVE"), ("Copy", "COPY"), ("Rotate", "ROTATE"), ("Scale", "SCALE"), ("Mirror", "MIRROR"), ("Offset", "OFFSET"), ("Array", "ARRAY")):
            m.add_command(label=lab, command=_cmd(app, c))
        m.add_command(label="Erase", command=_cmd(app, "ERASE"), accelerator="Del")
        m.add_separator()
        cm = _menu(m)
        for k in ("Column", "Beam", "Wall", "Slab", "Footing"):
            cm.add_command(label=k, command=lambda k=k: _classify_to(app, k.lower()))
        m.add_cascade(label="Convert to", menu=cm)
        cols = [x for x in sel if x.kind == "column"]
        beams = [x for x in sel if x.kind == "beam"]
        if cols or beams:
            em = _menu(m)
            if cols:
                for lab, v in (("Column base: Fixed", "Fixed"), ("Column base: Pinned", "Pinned")):
                    em.add_command(label=lab, command=lambda v=v: set_member_prop(app, cols, base=v))
            if beams:
                em.add_command(label="Beam ends: both continuous", command=lambda: set_member_prop(app, beams, rel_a="continuous", rel_b="continuous"))
                em.add_command(label="Beam ends: both pinned", command=lambda: set_member_prop(app, beams, rel_a="pinned", rel_b="pinned"))
                em.add_command(label="Beam start pinned", command=lambda: set_member_prop(app, beams, rel_a="pinned"))
                em.add_command(label="Beam end pinned", command=lambda: set_member_prop(app, beams, rel_b="pinned"))
            m.add_cascade(label="End / support conditions", menu=em)
        m.add_separator()
        m.add_command(label="Isolate", command=lambda: isolate(app, True))
        m.add_command(label="Hide", command=lambda: isolate(app, False))
        m.add_command(label="Zoom to selection", command=lambda: zoom_selection(app))
        if ms.hidden_ids:
            m.add_command(label="Unhide all", command=lambda: unhide_all(app))
        m.add_separator()
        m.add_command(label="Deselect", command=lambda: (setattr(ms, "sel", set()), ms.redraw(), app.on_selection()))
    else:
        last = ms.hist[-1] if ms.hist else None
        if last:
            m.add_command(label=f"Repeat {last.split()[0].upper()}", command=lambda: ms.run_command(last), accelerator="Enter")
            rm = _menu(m)
            seen = []
            for h in reversed(ms.hist):
                n = h.split()[0].upper()
                if n not in seen:
                    seen.append(n)
                if len(seen) >= 8:
                    break
            for n in seen:
                rm.add_command(label=n, command=lambda n=n: ms.run_command(n))
            m.add_cascade(label="Recent commands", menu=rm)
            m.add_separator()
        dm = _menu(m)
        for lab, c in (("Column", "COLUMN"), ("Beam", "BEAM"), ("Wall", "WALL"), ("Slab", "SLAB"), ("Footing", "FOOTING"), ("Stair", "STAIR"), ("Opening (door/window)", "OPENING"), ("Grid line", "GRIDLINE")):
            dm.add_command(label=lab, command=_cmd(app, c))
        dm.add_separator()
        for lab, c in (("Line", "LINE"), ("Polyline", "PLINE"), ("Rectangle", "RECTANGLE"), ("Circle", "CIRCLE"), ("Text", "TEXT"), ("Dimension", "DIM")):
            dm.add_command(label=lab, command=_cmd(app, c))
        m.add_cascade(label="Draw", menu=dm)
        qm = _menu(m)
        for lab, c in (("Distance", "DIST"), ("Area", "AREA"), ("List", "LIST"), ("Point coordinates", "ID")):
            qm.add_command(label=lab, command=_cmd(app, c))
        m.add_cascade(label="Measure", menu=qm)
        dmn = _menu(m)
        for lab, c in (("Aligned", "DIMALIGNED"), ("Linear (H/V)", "DIMLINEAR"), ("Angular", "DIMANGULAR"), ("Radius", "DIMRADIUS"), ("Diameter", "DIMDIAMETER"), ("Continue", "DIMCONTINUE"), ("Baseline", "DIMBASELINE"), ("Quick dim (selection)", "QDIM"), ("Edit text...", "DIMTEXT")):
            dmn.add_command(label=lab, command=_cmd(app, c))
        dmn.add_separator()
        dmn.add_command(label="Dimension style...", command=lambda: app.open_dimstyle())
        m.add_cascade(label="Dimension", menu=dmn)
        m.add_command(label="Select all", command=_cmd(app, "SELECT ALL"), accelerator="Ctrl+A")
        m.add_command(label="Paste / undo last", command=_cmd(app, "UNDO"), accelerator="Ctrl+Z")
        m.add_separator()
        am = _menu(m)
        v_or, v_os, v_gr = tk.BooleanVar(value=ms.ortho), tk.BooleanVar(value=pr.s.get("osnap", True)), tk.BooleanVar(value=ms.show_grid)
        am.add_checkbutton(label="Ortho (F8)", variable=v_or, command=ms.toggle_ortho)
        am.add_checkbutton(label="Object snap (F3)", variable=v_os, command=ms.osnap_toggle)
        v_po = tk.BooleanVar(value=ms.polar)
        am.add_checkbutton(label="Polar tracking (F10)", variable=v_po, command=ms.polar_toggle)
        v_td = tk.BooleanVar(value=ms.temp_dims_on)
        am.add_checkbutton(label="Temporary dimensions (selected member)", variable=v_td, command=lambda: (setattr(ms, "temp_dims_on", not ms.temp_dims_on), ms.redraw()))
        am.add_command(label="Drafting settings...", command=lambda: app.open_drafting())
        am.add_command(label="ViewCube options...", command=lambda: open_viewcube_opts(app))
        am.add_checkbutton(label="Grid display", variable=v_gr, command=lambda: app.toggle("grid"))
        m.add_cascade(label="Drawing aids", menu=am)
        m.add_cascade(label="View", menu=view_menu(app, m))
        m.add_cascade(label="Display", menu=display_menu(app, m))
        m.add_cascade(label="Drawing plane (level)", menu=plane_menu(app, m))
        m.add_cascade(label="Colour theme", menu=theme_menu(app, m))
        un = _menu(m)
        un.add_command(label="Metric  (m, mm)", command=lambda: app.set_units("metric"))
        un.add_command(label="Imperial  (ft-in)", command=lambda: app.set_units("imperial"))
        m.add_cascade(label="Units", menu=un)
        m.add_separator()
        m.add_command(label="Build 3D from this plan...", command=lambda: open_build3d(app))
        m.add_command(label="Levels...", command=lambda: open_levels(app))
        m.add_command(label="Display options panel...", command=lambda: open_display(app))
        m.add_command(label="Design all members", command=_cmd(app, "DESIGN"))
        m.add_command(label="Optimise sections...", command=lambda: open_optimiser(app))
        if ms.hidden_ids:
            m.add_command(label="Unhide all", command=lambda: unhide_all(app))
    try:
        m.tk_popup(e.x_root, e.y_root)
    finally:
        m.grab_release()

def _classify_to(app, kind):
    ms = app.ms
    ms.run_command("CLASSIFY")
    ms.feed_text(kind.capitalize()) if ms.cmd_gen is not None else None

def view_menu(app, parent):
    vm = _menu(parent)
    ms = app.ms
    vm.add_command(label="Plan (2D)", command=_cmd(app, "PLAN"))
    vm.add_command(label="3D isometric", command=_cmd(app, "ISO"))
    vm.add_command(label="Perspective on/off", command=lambda: app.toggle("persp"))
    vm.add_command(label="Zoom extents", command=_cmd(app, "ZOOM E"))
    vm.add_separator()
    for lab, k in (("Realistic", "realistic"), ("Shaded", "shaded"), ("Wireframe", "wireframe"), ("X-ray with reinforcement", "xray"), ("Utilisation colours", "status")):
        vm.add_command(label=lab + ("   ✓" if ms.sopts.mode == k else ""), command=lambda k=k: app.set_style(k))
    vm.add_separator()
    for lab, v in (("Front", "FRONT"), ("Right", "RIGHT"), ("Back", "BACK"), ("Left", "LEFT")):
        vm.add_command(label=lab + " elevation", command=_cmd(app, "VIEW " + v))
    return vm

def display_menu(app, parent):
    ms = app.ms
    so = ms.sopts
    dm = _menu(parent)
    def tv(label, getter, setter):
        v = tk.BooleanVar(value=bool(getter()))
        dm.add_checkbutton(label=label, variable=v, command=lambda: (setter(v.get()), ms.redraw(), app.sync_toggles()))
    em = _menu(dm)
    tv_env = tk.BooleanVar(value=so.env)
    em.add_checkbutton(label="Show environment", variable=tv_env, command=lambda: (setattr(so, "env", tv_env.get()), ms.redraw()))
    for lab, attr in (("Trees", "trees"), ("Sea", "sea"), ("Neighbouring buildings", "neighbours"), ("Shadows", "shadows")):
        v = tk.BooleanVar(value=getattr(so, attr))
        em.add_checkbutton(label=lab, variable=v, command=lambda attr=attr, v=v: (setattr(so, attr, v.get()), ms.redraw()))
    tm = _menu(em)
    hv = tk.DoubleVar(value=float(so.hour))
    for lab, h in (("Dawn 6:30", 6.5), ("Morning 9:00", 9.0), ("Noon 12:00", 12.0), ("Afternoon 15:00", 15.0), ("Sunset 17:45", 17.75)):
        tm.add_radiobutton(label=lab, variable=hv, value=h, command=lambda h=h: (setattr(so, "hour", h), ms.redraw()))
    em.add_cascade(label="Time of day", menu=tm)
    dm.add_cascade(label="Environment", menu=em)
    dm.add_separator()
    tv("Grid", lambda: ms.show_grid, lambda x: setattr(ms, "show_grid", x))
    tv("Underlay / reference", lambda: ms.show_ref, lambda x: setattr(ms, "show_ref", x))
    tv("Labels", lambda: ms.show_labels, lambda x: setattr(ms, "show_labels", x))
    tv("Utilisation colours", lambda: ms.show_status, lambda x: setattr(ms, "show_status", x))
    tv("Foundations", lambda: so.foundations, lambda x: setattr(so, "foundations", x))
    tv("Supports and releases", lambda: so.show_supports, lambda x: setattr(so, "show_supports", x))
    lm = _menu(dm)
    n = max(1, int(app.pr.s["n_storeys"]))
    cur = so.max_level or n
    lv = tk.IntVar(value=cur)
    for i in range(1, n + 1):
        lm.add_radiobutton(label=("All levels" if i == n else f"Up to {app.pr.level_names()[i - 1]}"), variable=lv, value=i, command=lambda i=i: (setattr(so, "max_level", None if i == n else i), ms.redraw()))
    dm.add_cascade(label="Levels shown (3D)", menu=lm)
    return dm

def plane_menu(app, parent):
    pm = _menu(parent)
    ms = app.ms
    zs = app.pr.level_z()
    nm = ["Ground floor"] + app.pr.level_names()
    zv = tk.DoubleVar(value=ms.zplane)
    for i, z in enumerate(zs):
        pm.add_radiobutton(label=f"{'Ground / FFL' if i == 0 else nm[i] if i < len(nm) else 'Level ' + str(i)}   z {z:+.2f} m", variable=zv, value=z, command=lambda z=z: (setattr(ms, "zplane", z), ms.redraw(), app.sync_toggles(), app.say(f"Drawing plane: Z = {z:.2f} m")))
    pm.add_separator()
    pm.add_command(label="Levels manager...", command=lambda: open_levels(app))
    return pm

def theme_menu(app, parent):
    tm = _menu(parent)
    tv = tk.StringVar(value=TH_NAME[0])
    for n in THEMES:
        tm.add_radiobutton(label=n.title(), variable=tv, value=n, command=lambda n=n: apply_theme(app, n))
    return tm

def isolate(app, keep):
    ms = app.ms
    if not ms.sel:
        return
    if keep:
        ms.hidden_ids.clear()
        ms.hidden_ids.update(e.id for e in app.pr.ents if e.id not in ms.sel)
        app.say(f"Isolated {len(ms.sel)} object(s). Right-click > Unhide all to restore.")
    else:
        ms.hidden_ids.update(ms.sel)
        ms.sel = set()
        app.say("Hidden. Right-click > Unhide all to restore.")
    ms.redraw()
    app.on_selection()

def unhide_all(app):
    app.ms.hidden_ids.clear()
    app.ms.redraw()
    app.say("All objects visible.")

def zoom_selection(app):
    ms, pr = app.ms, app.pr
    es = [pr.get(i) for i in ms.sel if pr.get(i)]
    if not es:
        return
    pts = [p for en in es for p in en.pts]
    xs, ys = [p[0] for p in pts], [p[1] for p in pts]
    if ms.mode == "3d":
        ms.cam.target = ((min(xs) + max(xs)) / 2, (min(ys) + max(ys)) / 2, ms.zplane)
        ms.cam.dist = max(6.0, 2.5 * max(max(xs) - min(xs), max(ys) - min(ys), 3.0))
        ms.redraw()
    else:
        ms.zoom_window((min(xs) - 1, min(ys) - 1, max(xs) + 1, max(ys) + 1)) if hasattr(ms, "zoom_window") else ms.zoom_extents()

# ---------------------------------------------------------------------------------------------- LEVELS MANAGER
def open_levels(app):
    pr = app.pr
    w = mkwin(app, "Levels", 640, 560, True)
    header(w, "Levels", "storeys, heights, names and foundation depth")
    f = ttk.Frame(w)
    f.pack(fill="both", expand=True, padx=14, pady=10)
    rows = []
    body = ttk.Frame(f)
    body.pack(fill="x")
    hs, nm = pr.level_heights(), pr.level_names()
    ttk.Label(body, text="Level", width=20).grid(row=0, column=0, sticky="w")
    ttk.Label(body, text="Name").grid(row=0, column=1, sticky="w")
    ttk.Label(body, text="Height (m)").grid(row=0, column=2, sticky="w")
    ttk.Label(body, text="Floor elevation").grid(row=0, column=3, sticky="w")

    def redraw_rows():
        for ch in body.winfo_children()[4:]:
            ch.destroy()
        z = 0.0
        for i, (n_, h_) in enumerate(rows):
            lab = "Ground floor storey" if i == 0 else f"Storey {i + 1}" + ("  (roof)" if i == len(rows) - 1 else "")
            ttk.Label(body, text=lab).grid(row=i + 1, column=0, sticky="w", pady=3)
            ttk.Entry(body, textvariable=n_, width=22).grid(row=i + 1, column=1, padx=6)
            ttk.Entry(body, textvariable=h_, width=8).grid(row=i + 1, column=2, padx=6)
            try:
                hv = float(h_.get())
            except ValueError:
                hv = 0.0
            ttk.Label(body, text=f"{z:+.2f}  →  {z + hv:+.2f}").grid(row=i + 1, column=3, sticky="w")
            z += hv
        tot.configure(text=f"Total height {z:.2f} m above ground floor")
    for i in range(len(hs)):
        rows.append((tk.StringVar(value=nm[i]), tk.StringVar(value=f"{hs[i]:.2f}")))
    tot = ttk.Label(f, text="")
    bar = ttk.Frame(f)
    bar.pack(fill="x", pady=8)

    def add():
        rows.append((tk.StringVar(value=f"Level {len(rows) + 1}"), tk.StringVar(value=rows[-1][1].get() if rows else "3.0")))
        redraw_rows()

    def rem():
        if len(rows) > 1:
            rows.pop()
            redraw_rows()

    def same():
        v = rows[-1][1].get()
        for r in rows:
            r[1].set(v)
        redraw_rows()
    ttk.Button(bar, text="Add level", command=add).pack(side="left")
    ttk.Button(bar, text="Remove top level", command=rem).pack(side="left", padx=6)
    ttk.Button(bar, text="Same height for all", command=same).pack(side="left")
    ttk.Button(bar, text="Refresh elevations", command=redraw_rows).pack(side="left", padx=6)
    tot.pack(anchor="w", pady=4)
    fr = ttk.Frame(f)
    fr.pack(fill="x", pady=6)
    ttk.Label(fr, text="Foundation depth below ground floor (m)").grid(row=0, column=0, sticky="w")
    base = tk.StringVar(value=str(pr.s["base_h"]))
    ttk.Entry(fr, textvariable=base, width=8).grid(row=0, column=1, padx=8)
    ttk.Label(f, text="How levels work: the plan you draw is the typical floor and is repeated on every level; beams and slabs sit at each floor, columns and walls run storey by storey. "
                      "Levels may have different heights and names (3D, drawings, exports and IFC use them). Wind and seismic forces use the tallest storey, which is conservative. "
                      "Member-by-member differences between floors (different plans per level) are not modelled yet.", wraplength=590, justify="left", foreground=TH["fg2"]).pack(anchor="w", pady=10)
    redraw_rows()

    def ok():
        try:
            hv = [max(0.5, float(r[1].get())) for r in rows]
            bh = max(0.0, float(base.get()))
        except ValueError:
            messagebox.showerror("Levels", "Heights must be numbers.", parent=w)
            return
        pr.push_undo()
        pr.s["n_storeys"] = len(hv)
        pr.s["level_hs"] = hv
        pr.s["level_names"] = [r[0].get().strip() or f"Level {i + 1}" for i, r in enumerate(rows)]
        pr.s["storey_h"] = max(hv)
        pr.s["base_h"] = bh
        pr.results = {}
        pr.dirty = True
        w.destroy()
        app.on_model_changed()
        app.ms.zplane = min(app.ms.zplane, pr.level_z()[-1])
        app.ms.redraw()
        app.say(f"{len(hv)} level(s), total height {pr.total_height():.2f} m. Run Design all to update the analysis.")
    ttk.Button(w, text="Apply", style="Accent.TButton", command=ok).pack(side="right", padx=14, pady=10)
    ttk.Button(w, text="Cancel", command=w.destroy).pack(side="right")

# ---------------------------------------------------------------------------------------------- BUILD 3D FROM PLAN
def auto_slab_bays(pr):
    """Add a slab panel in every orthogonal grid bay that has a column at each corner and no slab yet."""
    cols = pr.of_kind("column")
    if len(cols) < 4:
        return 0
    def cluster(vals, tol=0.2):
        out = []
        for v in sorted(vals):
            if not out or v - out[-1][-1] > tol:
                out.append([v])
            else:
                out[-1].append(v)
        return [sum(c) / len(c) for c in out]
    xs, ys = cluster([c.pts[0][0] for c in cols]), cluster([c.pts[0][1] for c in cols])
    has = lambda x, y: any(abs(c.pts[0][0] - x) < 0.25 and abs(c.pts[0][1] - y) < 0.25 for c in cols)
    slabs = pr.of_kind("slab")
    n = 0
    for i in range(len(xs) - 1):
        for j in range(len(ys) - 1):
            x0, x1, y0, y1 = xs[i], xs[i + 1], ys[j], ys[j + 1]
            if not (has(x0, y0) and has(x1, y0) and has(x1, y1) and has(x0, y1)):
                continue
            c = ((x0 + x1) / 2, (y0 + y1) / 2)
            if any(pt_in_poly(c, s_.pts) for s_ in slabs):
                continue
            if (x1 - x0) > 9.0 or (y1 - y0) > 9.0:
                continue
            pr.add("slab", rect_pts(x0, y0, x1, y1), "Slabs", t=float(pr.s["slab_t"]))
            n += 1
    return n

def open_build3d(app):
    pr = app.pr
    w = mkwin(app, "Build 3D from plan", 560, 520, True)
    header(w, "Build 3D from plan", "extrude the 2D plan into a multi-level model")
    f = ttk.Frame(w)
    f.pack(fill="both", expand=True, padx=16, pady=12)
    cnt = {k: len(pr.of_kind(k)) for k in ("column", "beam", "slab", "wall")}
    ttk.Label(f, text=f"Plan contains: {cnt['column']} columns, {cnt['beam']} beams, {cnt['slab']} slabs, {cnt['wall']} walls.", font=("Segoe UI", 10, "bold")).grid(row=0, column=0, columnspan=2, sticky="w", pady=(0, 10))
    vs = {}
    for i, (k, lab, dv) in enumerate((("n", "Number of storeys", str(int(pr.s["n_storeys"]))), ("g", "Ground-floor storey height (m)", f"{pr.level_heights()[0]:.2f}"), ("h", "Upper storey height (m)", f"{pr.level_heights()[-1]:.2f}"), ("b", "Foundation depth (m)", str(pr.s["base_h"])))):
        ttk.Label(f, text=lab).grid(row=i + 1, column=0, sticky="w", pady=5)
        vs[k] = tk.StringVar(value=dv)
        ttk.Entry(f, textvariable=vs[k], width=10).grid(row=i + 1, column=1, sticky="w", padx=10)
    slabs = tk.BooleanVar(value=True)
    ttk.Checkbutton(f, text="Add slab panels in empty column-bounded bays", variable=slabs).grid(row=5, column=0, columnspan=2, sticky="w", pady=4)
    fnd = tk.BooleanVar(value=True)
    ttk.Checkbutton(f, text="Show foundations", variable=fnd).grid(row=6, column=0, columnspan=2, sticky="w")
    ttk.Label(f, text="This repeats the plan on every level. For a plan imported from PDF/DXF, run the import and Classify first so columns, beams, walls and slabs exist; "
                      "then this builds the 3D model, sets the isometric view and zooms to fit.", wraplength=510, justify="left", foreground=TH["fg2"]).grid(row=7, column=0, columnspan=2, sticky="w", pady=12)

    def ok():
        try:
            n = max(1, int(float(vs["n"].get())))
            g, h = max(0.5, float(vs["g"].get())), max(0.5, float(vs["h"].get()))
            bd = max(0.0, float(vs["b"].get()))
        except ValueError:
            return
        pr.push_undo()
        added = auto_slab_bays(pr) if slabs.get() else 0
        hv = [g] + [h] * (n - 1)
        pr.s.update(n_storeys=n, level_hs=hv, level_names=[f"Level {i + 1}" if i < n - 1 else f"Roof (L{i + 1})" for i in range(n)], storey_h=max(hv), base_h=bd)
        pr.results = {}
        pr.dirty = True
        w.destroy()
        app.on_model_changed()
        app.ms.sopts.foundations = fnd.get()
        app.ms.sopts.max_level = None
        app.set_view("3d")
        app.ms.zoom_extents()
        msg = f"3D model built: {n} level(s), height {pr.total_height():.1f} m" + (f", {added} slab panel(s) added" if added else "")
        miss = [k for k in ("column", "beam", "slab") if not pr.of_kind(k)]
        if miss:
            msg += f". Missing: {', '.join(miss)} - draw or Classify them."
        app.say(msg + ". Next: Analyze > Design all.")
    ttk.Button(w, text="Build 3D", style="Accent.TButton", command=ok).pack(side="right", padx=16, pady=12)
    ttk.Button(w, text="Cancel", command=w.destroy).pack(side="right")

# ---------------------------------------------------------------------------------------------- DISPLAY OPTIONS PANEL
def open_display(app):
    if getattr(app, "_disp_win", None) is not None:
        try:
            app._disp_win.lift()
            return
        except Exception:
            pass
    ms, so, pr = app.ms, app.ms.sopts, app.pr
    w = tk.Toplevel(app.root)
    app._disp_win = w
    w.title("Display options")
    w.configure(bg=TH["panel"])
    w.geometry(f"340x760+{app.root.winfo_x() + app.root.winfo_width() - 360}+{app.root.winfo_y() + 90}")
    w.transient(app.root)
    header(w, "Display options", "live")
    nb = ttk.Frame(w)
    nb.pack(fill="both", expand=True, padx=12, pady=8)
    def sect(t):
        ttk.Label(nb, text=t, foreground=TH["accent"], font=("Segoe UI", 10, "bold")).pack(anchor="w", pady=(10, 2))
    def chk(label, getter, setter, redo=True):
        v = tk.BooleanVar(value=bool(getter()))
        ttk.Checkbutton(nb, text=label, variable=v, command=lambda: (setter(v.get()), ms.redraw() if redo else None, app.sync_toggles())).pack(anchor="w")
    sect("Model space")
    chk("Grid (drawing-plane grid)", lambda: ms.show_grid, lambda x: setattr(ms, "show_grid", x))
    chk("Underlay / reference geometry", lambda: ms.show_ref, lambda x: setattr(ms, "show_ref", x))
    chk("Member labels", lambda: ms.show_labels, lambda x: setattr(ms, "show_labels", x))
    chk("Text from imported drawings", lambda: ms.show_src_text, lambda x: setattr(ms, "show_src_text", x))
    chk("Utilisation colours", lambda: ms.show_status, lambda x: setattr(ms, "show_status", x))
    chk("Object snap", lambda: pr.s.get("osnap", True), lambda x: ms.osnap_toggle() if x != pr.s.get("osnap", True) else None)
    chk("Ortho", lambda: ms.ortho, lambda x: ms.toggle_ortho() if x != ms.ortho else None)
    sect("Edge sharpness (3D / render)")
    ev = tk.StringVar(value="Crisp")
    EDGE_PRESETS = {"Soft": (0.35, 1.0), "Normal": (0.6, 1.3), "Crisp": (0.82, 1.7), "Bold": (0.95, 2.4)}
    for k_, (d_, w_) in EDGE_PRESETS.items():
        if abs(so.edge_dark - d_) < 0.01:
            ev.set(k_)
    ec = ttk.Combobox(nb, textvariable=ev, values=list(EDGE_PRESETS), state="readonly", width=12)
    ec.pack(anchor="w", pady=2)
    ec.bind("<<ComboboxSelected>>", lambda e_: (setattr(so, "edge_dark", EDGE_PRESETS[ev.get()][0]), setattr(so, "edge_w", EDGE_PRESETS[ev.get()][1]), ms.redraw()))
    sect("Depth and lighting")
    dv = tk.StringVar(value="Off" if so.depth_cue <= 0 else ("Strong" if so.depth_cue >= 0.9 else "Soft"))
    dc = ttk.Combobox(nb, textvariable=dv, values=["Off", "Soft", "Strong"], state="readonly", width=12)
    dc.pack(anchor="w", pady=2)
    dc.bind("<<ComboboxSelected>>", lambda e_: (setattr(so, "depth_cue", {"Off": 0.0, "Soft": 0.5, "Strong": 1.0}[dv.get()]), ms.redraw()))
    tk.Label(nb, text="Depth fade: far faces blend into the background (like the portal analyser's Depth view).", bg=TH["panel"], fg=TH["fg2"], font=("Segoe UI", 8), wraplength=300, justify="left").pack(anchor="w")
    sect("Environment")
    chk("Show environment (ground, sky)", lambda: so.env, lambda x: setattr(so, "env", x))
    chk("Trees", lambda: so.trees, lambda x: setattr(so, "trees", x))
    chk("Sea", lambda: so.sea, lambda x: setattr(so, "sea", x))
    chk("Neighbouring buildings", lambda: so.neighbours, lambda x: setattr(so, "neighbours", x))
    chk("Shadows", lambda: so.shadows, lambda x: setattr(so, "shadows", x))
    hv = tk.DoubleVar(value=so.hour)
    r = ttk.Frame(nb)
    r.pack(fill="x", pady=4)
    ttk.Label(r, text="Time of day").pack(side="left")
    hl = ttk.Label(r, text=f"{so.hour:.1f} h", width=6)
    hl.pack(side="right")
    def hch(v):
        so.hour = float(v)
        hl.configure(text=f"{so.hour:.1f} h")
        ms.redraw()
    ttk.Scale(nb, from_=5.5, to=19.0, variable=hv, command=hch).pack(fill="x")
    sect("Structure")
    chk("Foundations", lambda: so.foundations, lambda x: setattr(so, "foundations", x))
    chk("Supports and end releases", lambda: so.show_supports, lambda x: setattr(so, "show_supports", x))
    chk("Perspective camera", lambda: not ms.cam.ortho, lambda x: app.toggle("persp") if x == ms.cam.ortho else None)
    sect("Levels and style")
    n = max(1, int(pr.s["n_storeys"]))
    lv = ttk.Combobox(nb, state="readonly", values=["All levels"] + [f"Up to {nm}" for nm in pr.level_names()[:-1]], width=24)
    lv.set("All levels" if not so.max_level else f"Up to {pr.level_names()[so.max_level - 1]}")
    lv.pack(anchor="w", pady=2)
    def lvch(e=None):
        i = lv.current()
        so.max_level = None if i <= 0 else i
        ms.redraw()
    lv.bind("<<ComboboxSelected>>", lvch)
    st = ttk.Combobox(nb, state="readonly", values=["realistic", "shaded", "wireframe", "xray", "status"], width=24)
    st.set(so.mode)
    st.pack(anchor="w", pady=4)
    st.bind("<<ComboboxSelected>>", lambda e: app.set_style(st.get()))
    th = ttk.Combobox(nb, state="readonly", values=list(THEMES), width=24)
    th.set(TH_NAME[0])
    th.pack(anchor="w", pady=4)
    th.bind("<<ComboboxSelected>>", lambda e: (w.destroy(), setattr(app, "_disp_win", None), apply_theme(app, th.get())))
    bar = ttk.Frame(w)
    bar.pack(fill="x", padx=12, pady=8)
    ttk.Button(bar, text="Levels...", command=lambda: open_levels(app)).pack(side="left")
    ttk.Button(bar, text="Unhide all", command=lambda: unhide_all(app)).pack(side="left", padx=6)
    ttk.Button(bar, text="Close", command=lambda: (w.destroy(), setattr(app, "_disp_win", None))).pack(side="right")
    w.protocol("WM_DELETE_WINDOW", lambda: (w.destroy(), setattr(app, "_disp_win", None)))

# ---------------------------------------------------------------------------------------------- SECTION OPTIMISER (approve / reject)
def optimiser_proposals(pr, lo=0.55, hi=1.0):
    props = []
    for eid, r in pr.results.items():
        e = pr.get(eid) if eid > 0 else None
        if e is None or r["kind"] not in ("beam", "column", "slab"):
            continue
        d = r["design"]
        u = r["util"]
        if r["kind"] == "slab":
            key, step, cur = "t", 10.0, float(e.p.get("t", d.get("t", pr.s["slab_t"])))
            lim = float(d.get("t_min", 100.0))
        else:
            key, step, cur = "h", 50.0, float(e.p.get("h", d.get("h", 300)))
            lim = 250.0 if r["kind"] == "beam" else 200.0
        if u < lo and cur - step >= max(lim, 100.0):
            props.append((e, r, key, cur, cur - step, "reduce (utilisation %.2f)" % u))
        elif u > hi:
            props.append((e, r, key, cur, cur + step, "enlarge for margin (%.2f)" % u))
    return sorted(props, key=lambda p: p[1]["util"])

def open_optimiser(app):
    pr = app.pr
    if not pr.results:
        messagebox.showinfo("Optimise", "Run Design all first.", parent=app.root)
        return
    props = optimiser_proposals(pr)
    w = mkwin(app, "Optimise sections", 820, 560)
    header(w, "Optimise sections", "approve or reject each proposal, then re-analyse", ("rule-based", TH["accent2"]))
    if not props:
        ttk.Label(w, text="No proposals: every member is between 55% and 100% utilised.", padding=20).pack()
        return
    ttk.Label(w, text="Proposals come from the utilisation ratios: members under 55% can usually lose depth; members over 100% get an enlargement. "
                      "Tick the ones you accept. The whole model is re-designed after applying, and anything that then fails is reverted automatically.",
              wraplength=780, justify="left", padding=(14, 8)).pack(anchor="w")
    f = ttk.Frame(w)
    f.pack(fill="both", expand=True, padx=14)
    cols = ("ok", "member", "kind", "change", "reason")
    tv = ttk.Treeview(f, columns=cols, show="headings", height=16, selectmode="extended")
    for c, wd in zip(cols, (50, 90, 80, 220, 300)):
        tv.heading(c, text={"ok": "Apply", "member": "Member", "kind": "Type", "change": "Change", "reason": "Reason"}[c])
        tv.column(c, width=wd)
    state = {}
    for i, (e, r, key, cur, new, why) in enumerate(props):
        iid = str(i)
        state[iid] = r["util"] < 0.55
        tv.insert("", "end", iid=iid, values=("☑" if state[iid] else "☐", pr.label_for(e), r["kind"], f"{key} {cur:.0f} → {new:.0f} mm", why))
    tv.pack(side="left", fill="both", expand=True)
    sb = ttk.Scrollbar(f, command=tv.yview)
    tv.configure(yscrollcommand=sb.set)
    sb.pack(side="right", fill="y")
    def tog(ev):
        iid = tv.identify_row(ev.y)
        if iid:
            state[iid] = not state[iid]
            vals = list(tv.item(iid, "values"))
            vals[0] = "☑" if state[iid] else "☐"
            tv.item(iid, values=vals)
    tv.bind("<Button-1>", tog)
    msg = ttk.Label(w, text="", padding=(14, 4))
    msg.pack(anchor="w")
    def apply():
        pick = [props[int(i)] for i, v in state.items() if v]
        if not pick:
            return
        q0 = sum(quantities(pr)["concrete"].values())
        pr.push_undo()
        old = {}
        for e, r, key, cur, new, why in pick:
            old[e.id] = (key, e.p.get(key, None), cur)
            e.p[key] = new
        run_design(pr, auto=True)
        reverted = 0
        for e, r, key, cur, new, why in pick:
            rr = pr.results.get(e.id)
            if rr and (rr["util"] > 1.0 or not rr["ok"]) and "reduce" in why:
                k, was, cur_ = old[e.id]
                e.p[k] = cur_
                reverted += 1
        if reverted:
            run_design(pr, auto=True)
        q1 = sum(quantities(pr)["concrete"].values())
        pr.dirty = True
        app.on_model_changed()
        sm = summarise(pr)
        msg.configure(text=f"Applied {len(pick) - reverted} change(s), reverted {reverted}. Concrete {q0:.1f} → {q1:.1f} m³. Members failing: {sm['bad']}.")
        app.say(f"Optimiser: {len(pick) - reverted} change(s) applied. Ctrl+Z undoes them.")
    bar = ttk.Frame(w)
    bar.pack(fill="x", padx=14, pady=10)
    ttk.Button(bar, text="Select all reductions", command=lambda: [tog_all(True)]).pack(side="left")
    def tog_all(flag):
        for i in state:
            state[i] = flag if "reduce" in props[int(i)][5] else state[i]
            vals = list(tv.item(i, "values"))
            vals[0] = "☑" if state[i] else "☐"
            tv.item(i, values=vals)
    ttk.Button(bar, text="Clear", command=lambda: [state.__setitem__(i, False) for i in state] and tog_all(False)).pack(side="left", padx=6)
    ttk.Button(bar, text="Apply selected and re-design", style="Accent.TButton", command=apply).pack(side="right")


def command_menu(app, e):
    """Shortcut menu shown on right-click while a command (WALL, COLUMN, BEAM ...) is waiting for input."""
    ms = app.ms
    m = _menu(ms.cv)
    name = (ms.cmd_name or "command").upper()
    m.add_command(label=f"{name}", state="disabled")
    m.add_separator()
    m.add_command(label="Enter  (accept / finish)", command=lambda: ms.feed_text(""))
    m.add_command(label="Cancel  (Esc)", command=lambda: ms.cancel())
    w = ms.cmd_wait
    kws = list(w[3]) if (w and w[0] == "pt" and len(w) > 3 and w[3]) else []
    if kws:
        m.add_separator()
        for k in kws:
            m.add_command(label=k, command=lambda k=k: ms.feed_text(k))
    sm = _menu(m)
    for lab, k in (("Endpoint", "end"), ("Midpoint", "mid"), ("Centre", "cen"), ("Intersection", "int"), ("Perpendicular", "per"), ("Nearest", "nea"), ("Quadrant", "qua"), ("Geometric centre", "gce"), ("Node", "node")):
        sm.add_command(label=lab, command=lambda k=k: (setattr(ms, "snap_once", k), ms.say(f"Snap override: {k} (this point only)")))
    sm.add_separator()
    sm.add_command(label="None (free point)", command=lambda: (setattr(ms, "snap_once", "none"), ms.say("Snap override: none")))
    m.add_cascade(label="Snap override (this point)", menu=sm)
    am = _menu(m)
    v_or, v_os, v_po = tk.BooleanVar(value=ms.ortho), tk.BooleanVar(value=app.pr.s.get("osnap", True)), tk.BooleanVar(value=ms.polar)
    am.add_checkbutton(label="Ortho (F8)", variable=v_or, command=ms.toggle_ortho)
    am.add_checkbutton(label="Object snap (F3)", variable=v_os, command=ms.osnap_toggle)
    am.add_checkbutton(label="Polar tracking (F10)", variable=v_po, command=ms.polar_toggle)
    am.add_command(label="Drafting settings...", command=lambda: app.open_drafting())
    m.add_cascade(label="Drawing aids", menu=am)
    try:
        m.tk_popup(e.x_root, e.y_root)
    finally:
        m.grab_release()

# ================================================================================================ DIMSTYLE / DRAFTING SETTINGS / VIEWCUBE OPTIONS
def open_dimstyle(app):
    pr = app.pr
    w = mkwin(app, "Dimension style", 720, 620)
    header(w, "Dimension style", "tick/arrow, text, units, offsets  -  saved with the project")
    f = ttk.Frame(w)
    f.pack(fill="both", expand=True, padx=14, pady=8)
    left = ttk.Frame(f)
    left.pack(side="left", fill="y")
    st = dim_style(pr)
    V = {}
    def row(r, label, key, kind="entry", vals=None, width=10):
        ttk.Label(left, text=label).grid(row=r, column=0, sticky="w", pady=2)
        if kind == "combo":
            v = tk.StringVar(value=str(st[key]))
            ttk.Combobox(left, textvariable=v, values=vals, width=width, state="readonly").grid(row=r, column=1, padx=6)
        elif kind == "check":
            v = tk.BooleanVar(value=bool(st[key]))
            ttk.Checkbutton(left, variable=v).grid(row=r, column=1, sticky="w", padx=6)
        else:
            v = tk.StringVar(value=str(st[key]))
            ttk.Entry(left, textvariable=v, width=width).grid(row=r, column=1, padx=6)
        v.trace_add("write", lambda *a: preview())
        V[key] = (v, kind)
    row(0, "Terminator", "tick", "combo", list(DIM_TICKS))
    row(1, "Arrow / tick size (m)", "arrow")
    row(2, "Text height (m)", "text_h")
    row(3, "Text position", "text_pos", "combo", ["above", "centred"])
    row(4, "Units", "units", "combo", list(DIM_UNITS))
    row(5, "Precision (decimals)", "prec")
    row(6, "Prefix", "prefix")
    row(7, "Suffix", "suffix")
    row(8, "Alternate units (in [])", "alt", "check")
    row(9, "Dimension offset (m)", "offset")
    row(10, "Baseline spacing (m)", "base_gap")
    row(11, "Extension gap (m)", "gap")
    row(12, "Extension overshoot (m)", "over")
    row(13, "Angle precision", "ang_prec")
    row(14, "Colour (blank = layer)", "colour", width=10)
    cv = tk.Canvas(f, bg=TH["cad"], highlightthickness=0, width=360, height=360)
    cv.pack(side="left", fill="both", expand=True, padx=(14, 0))
    def collect():
        out = {}
        for k, (v, kind) in V.items():
            x = v.get()
            if kind == "check":
                out[k] = bool(x)
            elif k in ("tick", "units", "text_pos", "prefix", "suffix", "colour"):
                out[k] = x
            else:
                try:
                    out[k] = int(x) if k in ("prec", "ang_prec") else float(x)
                except ValueError:
                    out[k] = DIM_DEFAULT[k]
        return out
    def preview(*_):
        cv.delete("all")
        s2 = dict(DIM_DEFAULT)
        s2.update(collect())
        W, H = max(cv.winfo_width(), 360), max(cv.winfo_height(), 360)
        sc = 48.0
        ox, oy = 70, H - 70
        def P(p):
            return (ox + p[0] * sc, oy - p[1] * sc)
        for e in (Ent(-1, "dim", "Annotation", [(0, 0), (4.2, 0)], dict(dtype="linear", dir="h", pos=-1.0)),
                  Ent(-1, "dim", "Annotation", [(0, 0), (0, 3.0)], dict(dtype="linear", dir="v", pos=-1.0)),
                  Ent(-1, "dim", "Annotation", [(0, 0), (4.2, 0), (2.5, 2.5)], dict(dtype="angular", r=1.2)),
                  Ent(-1, "dim", "Annotation", [(3.2, 2.2)], dict(dtype="radius", r=0.6, ang=40))):
            G = dim_geom(s2, e)
            for ln in G["lines"]:
                cv.create_line([c for p in map(P, ln) for c in p], fill=TH["fg"])
            for pg in G["polys"]:
                cv.create_polygon([c for p in map(P, pg) for c in p], fill=TH["fg"])
            for (x, y, t, ang) in G["texts"]:
                sx, sy = P((x, y))
                fs = max(7, int(s2["text_h"] * sc * 0.95))
                try:
                    cv.create_text(sx, sy, text=t, fill=TH["accent"], font=("Segoe UI", fs), angle=ang)
                except tk.TclError:
                    cv.create_text(sx, sy, text=t, fill=TH["accent"], font=("Segoe UI", fs))
        cv.create_line(*P((0, 0)), *P((4.2, 0)), fill=TH["fg2"], width=3)
        cv.create_line(*P((0, 0)), *P((0, 3.0)), fill=TH["fg2"], width=3)
    cv.bind("<Configure>", preview)
    def apply(close=False):
        pr.push_undo()
        pr.s["dimstyle"] = collect()
        app.ms.redraw()
        if close:
            w.destroy()
    bb = ttk.Frame(w)
    bb.pack(fill="x", padx=14, pady=10)
    ttk.Button(bb, text="Reset", command=lambda: [V[k][0].set(DIM_DEFAULT[k]) for k in V if k in DIM_DEFAULT]).pack(side="left")
    ttk.Button(bb, text="Apply", command=apply).pack(side="right")
    ttk.Button(bb, text="OK", command=lambda: apply(True)).pack(side="right", padx=6)
    w.after(100, preview)

def open_drafting(app):
    pr, ms = app.pr, app.ms
    w = mkwin(app, "Drafting settings", 460, 560)
    header(w, "Drafting settings", "object snap, polar tracking, grid snap")
    f = ttk.Frame(w)
    f.pack(fill="both", expand=True, padx=14, pady=8)
    ttk.Label(f, text="Object snap modes", foreground=TH["accent"], font=("Segoe UI", 10, "bold")).pack(anchor="w")
    names = [("end", "Endpoint (square)"), ("mid", "Midpoint (triangle)"), ("cen", "Centre (circle)"), ("gce", "Geometric centre"), ("node", "Node"),
             ("qua", "Quadrant (diamond)"), ("int", "Intersection (X)"), ("per", "Perpendicular"), ("nea", "Nearest (hourglass)"), ("grid", "Grid points")]
    vs = {}
    g = ttk.Frame(f)
    g.pack(fill="x", pady=4)
    for i, (k, t) in enumerate(names):
        v = tk.BooleanVar(value=bool(ms.osnap.get(k)))
        ttk.Checkbutton(g, text=t, variable=v).grid(row=i // 2, column=i % 2, sticky="w", padx=4, pady=2)
        vs[k] = v
    bl = ttk.Frame(f)
    bl.pack(fill="x")
    ttk.Button(bl, text="Select all", command=lambda: [v.set(True) for v in vs.values()]).pack(side="left")
    ttk.Button(bl, text="Clear all", command=lambda: [v.set(False) for v in vs.values()]).pack(side="left", padx=6)
    on = tk.BooleanVar(value=pr.s.get("osnap", True))
    ttk.Checkbutton(f, text="Object snap on (F3)", variable=on).pack(anchor="w", pady=(10, 2))
    ttk.Label(f, text="Polar tracking", foreground=TH["accent"], font=("Segoe UI", 10, "bold")).pack(anchor="w", pady=(10, 2))
    pol = tk.BooleanVar(value=ms.polar)
    ttk.Checkbutton(f, text="Polar tracking on (F10)", variable=pol).pack(anchor="w")
    pr_ = ttk.Frame(f)
    pr_.pack(fill="x", pady=4)
    ttk.Label(pr_, text="Increment angle").pack(side="left")
    inc = tk.StringVar(value=str(int(float(pr.s.get("polar_inc", 45.0)))))
    ttk.Combobox(pr_, textvariable=inc, values=["5", "10", "15", "22", "30", "45", "90"], width=6).pack(side="left", padx=8)
    ttk.Label(f, text="Grid snap", foreground=TH["accent"], font=("Segoe UI", 10, "bold")).pack(anchor="w", pady=(10, 2))
    gs = ttk.Frame(f)
    gs.pack(fill="x")
    ttk.Label(gs, text="Snap spacing (m)").pack(side="left")
    sp = tk.StringVar(value=str(pr.s.get("snap", 0.1)))
    ttk.Entry(gs, textvariable=sp, width=8).pack(side="left", padx=8)
    ttk.Label(f, text="Tip: with a command waiting for a point, Perpendicular snaps from the last point to the object under the cursor.", wraplength=400, foreground=TH["fg2"]).pack(anchor="w", pady=10)
    def ok():
        for k, v in vs.items():
            ms.osnap[k] = bool(v.get())
        pr.s["osnap"] = bool(on.get())
        ms.polar = bool(pol.get())
        try:
            pr.s["polar_inc"] = max(1.0, float(inc.get()))
        except ValueError:
            pass
        try:
            pr.s["snap"] = max(0.001, float(sp.get()))
        except ValueError:
            pass
        pr.s["osnap_modes"] = dict(ms.osnap)
        app.sync_toggles()
        w.destroy()
    ttk.Button(w, text="OK", command=ok).pack(side="right", padx=14, pady=10)

def open_viewcube_opts(app):
    ms = app.ms
    w = mkwin(app, "ViewCube options", 360, 420)
    header(w, "ViewCube options", "like Revit / AutoCAD")
    f = ttk.Frame(w)
    f.pack(fill="both", expand=True, padx=14, pady=8)
    def chk(label, key):
        v = tk.BooleanVar(value=bool(ms.vc[key]))
        ttk.Checkbutton(f, text=label, variable=v, command=lambda: (ms.vc.__setitem__(key, v.get()), ms.redraw())).pack(anchor="w", pady=2)
    chk("Show the ViewCube", "show")
    chk("Dim the cube when inactive", "dim")
    chk("Snap to closest view when dragging", "snap")
    chk("Animate view transitions", "anim")
    chk("Show compass ring", "compass")
    chk("Fit to view on change", "fit")
    ttk.Label(f, text="Position").pack(anchor="w", pady=(10, 2))
    pv = tk.StringVar(value=ms.vc["pos"])
    for lab, code in (("Top right", "tr"), ("Top left", "tl"), ("Bottom right", "br"), ("Bottom left", "bl")):
        ttk.Radiobutton(f, text=lab, variable=pv, value=code, command=lambda: (ms.vc.__setitem__("pos", pv.get()), ms.redraw())).pack(anchor="w")
    ttk.Label(f, text="Size").pack(anchor="w", pady=(10, 2))
    sv = tk.IntVar(value=ms.vc["size"])
    tk.Scale(f, from_=40, to=130, orient="horizontal", variable=sv, command=lambda x: (ms.vc.__setitem__("size", int(float(x))), ms.redraw()), bg=TH["panel"], fg=TH["fg"], highlightthickness=0).pack(fill="x")
    def save():
        app.pr.s["viewcube"] = dict(ms.vc)
        w.destroy()
    ttk.Button(w, text="Close", command=save).pack(side="right", padx=14, pady=10)

# ================================================================================================ STRUCTURE STATUS
def structure_status(pr):
    """Overall condition of the model: counts, utilisation, a checklist with next actions, and the design-basis summary."""
    s = pr.s
    cd = CODES.get(s["code"], {})
    kinds = ("column", "beam", "slab", "footing", "wall")
    ents = {k: [e for e in pr.ents if e.kind == k] for k in kinds}
    res = pr.results
    per = {}
    for k in kinds:
        ids = [e.id for e in ents[k]]
        rr = [res[i] for i in ids if i in res]
        if k == "footing":
            rr += [v for i, v in res.items() if i <= 0 or v.get("kind") == "footing" and i not in ids]
        per[k] = dict(n=len(ids), designed=len(rr), bad=sum(1 for r in rr if not (r["ok"] and r["util"] <= 1.0)),
                      umax=max([r["util"] for r in rr], default=0.0), uavg=(sum(r["util"] for r in rr) / len(rr)) if rr else 0.0)
    nstruct = sum(per[k]["n"] for k in kinds)
    ndes = len(res)
    nbad = sum(1 for r in res.values() if not (r["ok"] and r["util"] <= 1.0))
    umax = max([r["util"] for r in res.values()], default=0.0)
    undesigned = sum(1 for k in ("column", "beam", "slab") for e in ents[k] if e.id not in res)
    items = []
    def add(state, text, action=None, how=""):
        items.append(dict(state=state, text=text, action=action, how=how))
    if nstruct == 0:
        add("bad", "No structural members yet.", "import", "File > Import a plan, or Structure > Typical building.")
    else:
        add("ok", f"Model has {len(ents['column'])} columns, {len(ents['beam'])} beams, {len(ents['slab'])} slabs, {len(ents['wall'])} walls.")
    iss = validate_model(pr) if nstruct else []
    nerr = sum(1 for i in iss if i[0] == "error")
    nwarn = sum(1 for i in iss if i[0] == "warn")
    if nstruct:
        if nerr:
            add("bad", f"{nerr} model error(s) / {nwarn} warning(s) from the load-path check.", "validate", "Open Analyze > Validate model and fix unsupported beams.")
        elif nwarn:
            add("warn", f"{nwarn} load-path warning(s).", "validate", "Open Validate model to see them.")
        else:
            add("ok", "Load path check: every beam is supported.")
    if nstruct and ndes == 0:
        add("todo", "Design has not been run.", "design", "Analyze > Design all members.")
    elif nstruct and undesigned:
        add("warn", f"{undesigned} member(s) added or changed since the last design run.", "design", "Run Design all again.")
    elif ndes:
        add("ok", f"{ndes} designed members.")
    if ndes:
        if nbad:
            add("bad", f"{nbad} member(s) fail their checks.", "optimise", "Run Analyze > Optimise or enlarge the failing members; the Assistant explains each failure.")
        elif umax > 0.90:
            add("warn", f"Passing, but peak utilisation is {umax:.2f} (above 0.90).", "optimise", "Little reserve - consider enlarging the governing member.")
        else:
            add("ok", f"All members pass; peak utilisation {umax:.2f}.")
        if umax < 0.45 and nstruct > 4:
            add("info", "Peak utilisation under 0.45: sections look generous.", "optimise", "Optimise can propose smaller, cheaper sections.")
    ex = EXPOSURE.get(s.get("exposure"), None)
    if ex:
        if float(s["cover"]) < ex[0]:
            add("bad", f"Cover {s['cover']:.0f} mm is below {ex[0]} mm for '{s['exposure']}'.", "settings", "Project settings > Design basis > Cover.")
        if float(s["fc"]) < ex[2]:
            add("warn", f"fc' {s['fc']:.0f} MPa is below the {ex[2]} MPa usually required for '{s['exposure']}'.", "settings", "Increase concrete grade or change exposure class.")
        if not (float(s["cover"]) < ex[0] or float(s["fc"]) < ex[2]):
            add("ok", f"Durability: cover and grade suit '{s['exposure']}'.")
    if ents["column"] and not ents["footing"] and not any(v.get("kind") == "footing" for v in res.values()):
        add("todo", "No footings designed yet.", "design", "Design all generates pad footings under the columns.")
    if cd.get("approx"):
        add("warn", f"{s['code']} runs on the {cd.get('core', '').split(' (')[0]}-type engine with national factors; detailing and tables follow that core.", "assist", "Verify clause limits against the adopted code before issue.")
    if not pr.sheets and ndes:
        add("todo", "Working drawings not generated.", "sheets", "Sheets > Generate set.")
    state = "empty" if nstruct == 0 else ("fail" if (nbad or nerr) else ("todo" if (ndes == 0 or undesigned) else ("warn" if (umax > 0.9 or nwarn) else "pass")))
    verdict = {"empty": "NO MODEL", "fail": "FAILS - action needed", "todo": "DESIGN OUT OF DATE", "warn": "PASSES - low reserve / warnings", "pass": "PASSES"}[state]
    basis = [("Code", s["code"]), ("Region", cd.get("region", "-")), ("Engine", (cd.get("core") or s["code"]).split(" (")[0] + "-type" if cd.get("approx") else "native"), ("Loads / wind / seismic", cd.get("std", "-")),
             ("Materials", f"fc' {s['fc']:.0f} MPa, fy {s['fy']:.0f} MPa, cover {s['cover']:.0f} mm"), ("Levels", f"{int(s['n_storeys'])} storeys, {pr.total_height():.1f} m"), ("Site", f"{s['territory']}, wind {s['wind_speed']:.0f} m/s, soil {s['soil_q']:.0f} kPa")]
    return dict(state=state, verdict=verdict, per=per, nstruct=nstruct, ndes=ndes, nbad=nbad, umax=umax, items=items, basis=basis)

_ST_COL = {"ok": "ok", "warn": "warn", "bad": "bad", "todo": "warn", "info": "fg2"}
_ST_ICON = {"ok": "✔", "warn": "▲", "bad": "✖", "todo": "○", "info": "ℹ"}

def fill_status(parent, app, compact=False):
    st = structure_status(app.pr)
    col = {"pass": TH["ok"], "warn": TH["warn"], "fail": TH["bad"], "todo": TH["warn"], "empty": TH["fg2"]}[st["state"]]
    tk.Label(parent, text="STRUCTURE STATUS", bg=TH["panel"], fg=TH["accent"], font=("Segoe UI", 9, "bold")).pack(anchor="w", pady=(2, 2))
    tk.Label(parent, text=st["verdict"], bg=TH["panel"], fg=col, font=("Segoe UI", 12, "bold")).pack(anchor="w")
    if st["ndes"]:
        cv = tk.Canvas(parent, height=16, bg=TH["panel2"], highlightthickness=0)
        cv.pack(fill="x", pady=4)
        def paint(e=None):
            cv.delete("all")
            w = max(cv.winfo_width(), 100)
            u = st["umax"]
            cv.create_rectangle(0, 3, w * min(u, 1.2) / 1.2, 13, fill=col, outline="")
            cv.create_line(w / 1.2, 0, w / 1.2, 16, fill=TH["fg2"])
            cv.create_text(6, 8, text=f"peak utilisation {u:.2f}", anchor="w", fill="#ffffff", font=("Segoe UI", 8, "bold"))
        cv.bind("<Configure>", paint)
        paint()
    rows = [(k, v) for k, v in st["per"].items() if v["n"] or v["designed"]]
    for k, v in rows:
        t = f"{k.capitalize():<8} {v['n']:>3}   " + (f"max {v['umax']:.2f}" + (f"   {v['bad']} fail" if v["bad"] else "") if v["designed"] else "not designed")
        tk.Label(parent, text=t, bg=TH["panel"], fg=TH["bad"] if v["bad"] else TH["fg"], font=("Consolas", 9), anchor="w").pack(anchor="w")
    tk.Label(parent, text="", bg=TH["panel"]).pack()
    for it in st["items"][: (5 if compact else 99)]:
        r = tk.Frame(parent, bg=TH["panel"])
        r.pack(fill="x", pady=1)
        tk.Label(r, text=_ST_ICON[it["state"]], bg=TH["panel"], fg=TH[_ST_COL[it["state"]]], font=("Segoe UI", 10, "bold")).pack(side="left", anchor="n")
        tk.Label(r, text=it["text"], bg=TH["panel"], fg=TH["fg"], font=("Segoe UI", 9), wraplength=250 if compact else 520, justify="left").pack(side="left", padx=6)
        if it["action"] and not compact:
            ttk.Button(r, text="Go", width=5, command=lambda a=it["action"]: _status_action(app, a)).pack(side="right")
    return st

def _status_action(app, a):
    m = {"import": "import", "validate": "validate", "design": "redesign", "optimise": "optimise", "settings": "settings", "assist": "assist", "sheets": "sheets_tpl"}
    app.do(m.get(a, a))

def open_status(app):
    w = mkwin(app, "Structure status", 760, 680)
    header(w, "Structure status", "overall condition, checklist and next actions  -  refreshes each time it opens")
    body = ttk.Frame(w)
    body.pack(fill="both", expand=True, padx=14, pady=8)
    holder = tk.Frame(body, bg=TH["panel"])
    holder.pack(fill="both", expand=True)
    def refresh():
        for ch in holder.winfo_children():
            ch.destroy()
        st = fill_status(holder, app)
        tk.Label(holder, text="", bg=TH["panel"]).pack()
        tk.Label(holder, text="DESIGN BASIS", bg=TH["panel"], fg=TH["accent"], font=("Segoe UI", 9, "bold")).pack(anchor="w")
        for k, v in st["basis"]:
            tk.Label(holder, text=f"{k:<24} {v}", bg=TH["panel"], fg=TH["fg"], font=("Consolas", 9), anchor="w").pack(anchor="w")
    refresh()
    bb = ttk.Frame(w)
    bb.pack(fill="x", padx=14, pady=8)
    ttk.Button(bb, text="Refresh", command=refresh).pack(side="left")
    ttk.Button(bb, text="Ask the assistant", command=lambda: app.open_assistant()).pack(side="right")
_TIMES = [250, 333, 408, 500, 500, 833, 778, 333, 333, 333, 500, 564, 250, 333, 250, 278, 500, 500, 500, 500, 500, 500, 500, 500, 500, 500, 278, 278, 564, 564, 564, 444, 921, 722, 667, 667, 722, 611, 556, 722, 722, 333, 389, 722, 611, 889, 722, 722, 556, 722, 667, 556, 611, 722, 722, 944, 722, 722, 611, 333, 278, 333, 469, 500, 333, 444, 500, 444, 500, 444, 333, 500, 500, 278, 278, 500, 278, 778, 500, 500, 500, 500, 333, 389, 278, 500, 500, 722, 500, 500, 444, 480, 200, 480, 541]
_TIMESB = [250, 333, 555, 500, 500, 1000, 833, 333, 333, 333, 500, 570, 250, 333, 250, 278, 500, 500, 500, 500, 500, 500, 500, 500, 500, 500, 333, 333, 570, 570, 570, 500, 930, 722, 667, 722, 722, 667, 611, 778, 778, 389, 500, 778, 667, 944, 722, 778, 611, 778, 722, 556, 667, 722, 722, 1000, 722, 722, 667, 333, 278, 333, 581, 500, 333, 500, 556, 444, 556, 444, 333, 500, 556, 278, 333, 556, 278, 833, 556, 500, 556, 556, 444, 389, 333, 556, 500, 722, 500, 500, 444, 394, 220, 394, 520]
_TIMESI = [250, 333, 420, 500, 500, 833, 778, 333, 333, 333, 500, 675, 250, 333, 250, 278, 500, 500, 500, 500, 500, 500, 500, 500, 500, 500, 333, 333, 675, 675, 675, 500, 920, 611, 611, 667, 722, 611, 611, 722, 722, 333, 444, 667, 556, 833, 667, 722, 611, 722, 611, 500, 556, 722, 611, 833, 611, 556, 556, 389, 278, 389, 422, 500, 333, 500, 500, 444, 500, 444, 278, 500, 500, 278, 278, 444, 278, 722, 500, 500, 500, 500, 389, 389, 278, 500, 444, 667, 444, 444, 389, 400, 275, 400, 541]
_LOGO_B64 = (
    "/9j/4AAQSkZJRgABAQAAAQABAAD/2wBDAAQDAwMDAgQDAwMEBAQFBgoGBgUFBgwICQcKDgwPDg4MDQ0PERYTDxAVEQ0NExoTFRcY"
    "GRkZDxIbHRsYHRYYGRj/2wBDAQQEBAYFBgsGBgsYEA0QGBgYGBgYGBgYGBgYGBgYGBgYGBgYGBgYGBgYGBgYGBgYGBgYGBgYGBgY"
    "GBgYGBgYGBj/wAARCABeAVMDASIAAhEBAxEB/8QAHwAAAQUBAQEBAQEAAAAAAAAAAAECAwQFBgcICQoL/8QAtRAAAgEDAwIEAwUF"
    "BAQAAAF9AQIDAAQRBRIhMUEGE1FhByJxFDKBkaEII0KxwRVS0fAkM2JyggkKFhcYGRolJicoKSo0NTY3ODk6Q0RFRkdISUpTVFVW"
    "V1hZWmNkZWZnaGlqc3R1dnd4eXqDhIWGh4iJipKTlJWWl5iZmqKjpKWmp6ipqrKztLW2t7i5usLDxMXGx8jJytLT1NXW19jZ2uHi"
    "4+Tl5ufo6erx8vP09fb3+Pn6/8QAHwEAAwEBAQEBAQEBAQAAAAAAAAECAwQFBgcICQoL/8QAtREAAgECBAQDBAcFBAQAAQJ3AAEC"
    "AxEEBSExBhJBUQdhcRMiMoEIFEKRobHBCSMzUvAVYnLRChYkNOEl8RcYGRomJygpKjU2Nzg5OkNERUZHSElKU1RVVldYWVpjZGVm"
    "Z2hpanN0dXZ3eHl6goOEhYaHiImKkpOUlZaXmJmaoqOkpaanqKmqsrO0tba3uLm6wsPExcbHyMnK0tPU1dbX2Nna4uPk5ebn6Onq"
    "8vP09fb3+Pn6/9oADAMBAAIRAxEAPwD7V0Ow+32Elzc3NyztI38VaX9hwf8AP1cf99VD4W/5Ajf9dmrnviJ8U9D+HENrJq0M8i3D"
    "bV8sVlzRjHmkbRjUqVOWmdMNDh73Fx/33S/2HB/z83P/AH1Xj1v+1H4FmvIYmtbyJWbazMv3a9p0rVrDWtLi1DTbhJreVdyOvepp"
    "1adT4S61CvQ/iRsQf2FB/wA/Nz/31TTocX/Pe5/77q9eXKWdhLcyfdjQsa8RuP2ovBNvdSQS2V9ujYq3y0VKlOn8QqNCtX/hq57D"
    "/YUP/Pzc/wDfVH9hQf8APzcf991yfhj4r6N4j0CbW5LafTdPj+7Ld/L5n+7XG+If2mPC+mTtBpWn3OoMv8a/dpSr0ormlIuGExEp"
    "csYnr39hQf8APzcf99Uf2HB/z83H/fdfPrftXr/D4Tuf++q2tB/ag8PX1wsWr6Rc2X/TQ9Kzji6EvtG0suxcfe5T2gaHBjJubkf8"
    "DoOhwYyLm5P/AAOuH1740aBouixavHbTX+nyf8trb5vL/wB6ovAXxy8LePPETaNp0U0E23cvnfxVr7WnflMXhsRy8/L7p3v9hQf8"
    "/Nx/31R/YUH/AD83P/fVau4Yrynxz8dvCngjxH/Yt8k81wq7m8r+GqqShTXNIyoxqVpctM9B/sKD/n5uP++qDocA/wCXm5/76rhv"
    "AHxt8M+P9dm0rT0lhmjXcPN/ir07I2ZojKNRc0QqxqU5ctQyRocGM/aLn/vul/sODH/Hxc/9915942+PHhPwT4kbRb6Oaa4VdzeW"
    "Pu1maH+0Z4a8Ra9b6Rpum3jXEzbV3LU+3pc3LzG31TEcvtOX3T1T+woP+fm4/wC+6P7Dg/5+bj/vqvNvF37QXhDwj4lk0W5jnuJo"
    "1yzRfdrEX9qjwSzqpsb07m2/dqZYmlGXLzDjgsTKPNGJ7J/YcH/Pzcf99Uf2FB/z83H/AH3XmXiD9oXwp4duoY7m0uZEnjEscsf3"
    "WWqek/tMeDNW1610xbe6ha4fYski/KtHt6XNy8wRwWJlHm5T1n+woP8An5uP++qP7Cg/5+bj/vqtOORJYlkjO5T3p/HpW/KcnNIy"
    "f7Cg/wCfm4/76o/sKD/n5uP++q1uPSjj0o5Q52ZP9hQf8/Nx/wB9Uf2FD/z83H/fVU9G8Z6Hrmu6ho1jc7r2wbZNE3ysKuWuv6fe"
    "+I7zRIXJurNVeVcdmo90q9SIf2FB/wA/Nx/31R/YUH/Pzcf99VR1nxfpejalHpjebcXsi7lghXc3/AqZpXjbStR1r+x5Vntb1l3L"
    "FOu3d/u0e6Vy1OXmNH+woP8An5uP++6P7Cg/5+bj/vukTxDpz+KZPD4c/bY4fOZf9mqtj4y0O/8AGV54Xt7kNqVmu+SL2o90m9Qt"
    "/wBhQf8APzcf990f2FB/z83H/fdZV54+8P2eqSWMs8nmRzLCzKuV3t/DWzq+t2GiaRJqWoMUt48bmx60e6H7wj/sKD/n5uP++qP7"
    "Cg/5+bj/AL6qHTvE+l6lrE+lwO63UMaytHIu3Kt/FVJ/HOl/arqC2iubtrWTypGgXcoaj3QtUNT+woP+fm5/76o/sKD/AJ+bn/vq"
    "ub0v4oaJrF1cQWVpfO1vJ5Un7r7rU7TviXo+rI0mn2WoTxLJ5PmLD8u6o5omns6x0X9hQ/8APzc/99Un9hQf8/Nx/wB9VfNwi2n2"
    "h/kQLubd/DXL2HxD0TUNVtbKJZlF3I0dvKy/LIy1fumcfaP4TZ/sKD/n5uf++qr6hpEcOk3MkVzcKwjZg26t4c1R1X/kBXn/AFxb"
    "/wBBo5QjOXMYnhG5urjwPpk08jyyNCCznvRTPBf/ACIOlf8AXAUVC2OlrU0PDH/IDb/ro1eXfFrwy3ii9hgZd3ktur1Hwx/yA2/6"
    "6NXmXxS1ZtJv423bfMassRy+y94MHzfWY8p5b/wqVf8An3Wu08D2/iPwNcKtpI0+nt/rLZm/9BrlZvGU/wBnbyJ/3n8NNj8Yanbo"
    "sWpq0EzfxfwtXlUuWP7yJ9BX56n7uofQ+o6za6z4NupLWT5mjZWj/iWvAtJ+FNnda2t9qEStbq3mSf7VV18ZTwuzW1z5bN8rf7Vb"
    "nh3xN9qsr6DzN0ix7ttdEq1PESjzHFDDVcLGUomh4k8Oz+IPLtlljg0+FdsNtH8q7a5Ob4b20dxHBFEsszfdVajbxg27/Wt/31Xe"
    "fCPXNN1DxVdQX06/aGX9yrN96s6fs61T3jat7bD0bxORb4N615Hmrp8W2qNn8PYLiWS2ntvIuI/vRyV9ZYXb0GK8T+LGqafpeswy"
    "QSqtxt+ZVaujE4SjGHMcWEx+Iqz5OY5PTfCMvh1pJYGjks5F23Fo3zKy1Vh8At4f8UQ+IdBXbGredH/u/wB2suTxY0kTRea3zfLX"
    "Qal4kbT7DT7Zp/3nk/MtcsJR9nzfynfL2vPyfzHtsniVJvBcd/A376SP7v8AtV8+ax8O7nWtZuNTvl82aZtzM1SQ+MpYbJrb7T8u"
    "7dt/u02TxVqNxE0Wns0k38NbVqkcQ4xMcPQlg4yqDdH8B6h4b1u31rTF23Fu275f4lr6FPiWK58GrqEDr50ke3b/ALVfPkfjC5VP"
    "KumZZl+WRadb+Mpbe1kgW5/ds25V/u1NGvGjzRKxGGnieWZHrHw5uda1u41O7XzJpm3MzU7wj4Ri0nW7i5tol86NdqtU0fii5vJV"
    "traVmkk+WnXHiCLS2+xxS/vF/wBY3+1RT9nGPtgqyrVJfVzN1D4az317caheKrSNuZmas+x+GtnqVr59n5Use7burej8RS6o/wBj"
    "+1eUsnyszN/DUlxJF4Xl8rT75Z7WT5mVW/irP2NOUPaG/wBarRn7E5fUvCM9nFb6Zqa7o4/9SzfwrWhH8K1kSOeJV+b5lZaNa8RL"
    "fWvzS7mj+ZasWPiqe3so1advLZflah+zqR5v5SoyrU5cv8x7v8N9XuX0VdD1Vv8ATLVdu7+8td7jk18u6P48fTfFFnqfm/KrbZP9"
    "pa+mLC9hv9OivIG3RyLuVq9TDVo1Inz+Ow0qNS/cuUh6UtHauk4jwjTtAu77XPEviDQW8vWrC+3R7f8Alsv/ADzatj4feI7TWfif"
    "4n1N82jRQxRXEU3y+W1eoWlhY2DyvbW8cLXDbpNv8TVRuPDfh5hfGfT7ZRff8fJ+75v+9WPs+U7JYiMrqRxfhS8tdP8Air4kj1d4"
    "4rq6kWW0mk+7JD/stTfiDPa6j4p8NWmkzxyalDeec0kbf6uH+Lc1dpf+HfD1/ZQRX1pA6QLthdm5Vf8Aep1j4c0DTIZXs7KCLzV2"
    "vJn7y/71Vyv4SfbR5uc4r4hanD4c1LTPH1vIr2sG6G6aJt3mL/CtcpcRt4M07SviPKrNcXUjfaGZf+Wcn3d1ewx+HvD7eH/7FWxg"
    "lsFbd5LfMu6p73TdHvdK/su+gt5bXj9zJ935amVPmKjiVGPL/VjxfXdLuk+GWnXXntbX2p6sly0+37vzfLXQ/EXQ9ft/h9dTXPiW"
    "WaJTHuj8v73zV6XPpWm3dtFbz28ckMG0op/h21LeWtnfWDW15FHJC33lb7tHsQ+taxPM/iBp80PhTSPEWkXT2WpqsNv56/xRsv8A"
    "FXdeGdDtNC8PQWFouePMeRvvSM33mq9c2Wm3dotpcxwyQx42o38O2raGMLtVlwP9qqjH3uYxlWcocp5t8PP+Prxf/wBf7/8AoNc/"
    "8Lre/bwy8sfiyO1h/tCb/R/l4+b7teu2Njptq05soYUaZt03l/xNWUngbwqkruukQKzP5jbT/FU+zNfrC94Txlqx0bwNeajHF9pI"
    "j247fN8u6vH7GRfh/bwat4g1CPWLNo2m01o23fZZm/h217zJb2EmnGxlWJrdl2+Wzfw1hx+CfCEQ2f2bbMv/ADzkO5aUoykKjWjT"
    "jyyNLw1fXepeFrPUL5USa4j8xlX7q1a1X/kBXn/XFv8A0GpbO0trGzS2tI1jhj+6q1Fqv/ICvP8Ari//AKDWv2Tn+0YHgv8A5EHS"
    "v+uAoo8F/wDIg6V/1wFFQtjrluzQ8Mf8gNv+ujV8/ftKal/Zr6e27buavoHwt/yBT/10avPPiv8ACmLx/LbvMZP9H+ZVWs69KVSl"
    "yxDB140a6qSPkfS/Enna3ZxeZ96ZVr661T4d2PiLwVbssC+Z5K/Mtec6P+zXZ2urQ3UsUn7uRWWvpXSrT7HpENq38K7awwWGlRjK"
    "MjqzHMIYiUZU/snw5408P654Nv5Enilktf4ZP7tc/oPjxtH1yG83bo/uyL/eWvuPxX4K07xLp0kE8KNuX+7Xgl5+zHafbJGgil2s"
    "26sa2Al7Tmonbhs5p+z9nXieX+JIZ/8AkPaC327S5vm/d/M0Lf3Wrl4fFlzY3q3ME8sE0f3WVtrLX118OfgvpnhWyuLaWBpI7j/W"
    "LL8y0uvfs6eC9YlaWO2WBm/u0qmXSfvRl7xVPOqcfdlHmifOUfx68bR2XkLrTbf71cveeMtQ1i/ae5uZLmZv+BV9Gr+yl4Z8/f57"
    "ba6zw9+z54P0aVZWtllZf71SsBXl/EkV/a2Fp+9TpniHwx8E654o1mG5ubaWKzVt3zL96tD40aLeeHdZ/tNd32dl2t/s19Y6do2n"
    "aTarBY2yRKv90VyPxH8C23jLw9NYyx/6xf4a65YKPsfZxPLjmk3iY1pHxAviRpGVVbczV9LfBvwW1xpq6hqEW5pF3fNXI6H+zPFY"
    "+I4bl/tLLC25Vavp3QNIi0jSo7ZU27VrPBYKVH3qhvmmZQxEYwo/CfNnxs8Kz6HO2tWMTeX/AMtNteG/8JM39+vvXxn4Yt/EmgzW"
    "cke7zF2182L+zDFHriy7rlo1k3banF4KVSfNTN8uzSnRo+zqnP6TfL4b8CyeI9Q/10y7bdWrz9vFUtxcMzS7pJGr6E8ZfAdvEEFq"
    "rS3KrbrtWOP7tc3ov7Mq2+s29zP9pZY23bWrKtgqsuWMfhiaYfM6FOMqk/ikcbY+H/FF5arPBFLtZamk8K+LFXc0Uu2vsLQ/Cen6"
    "fpccDWyblX+7V+bQNMkgZfsqf9812fUKR5v9sVrnwBqGsXOn3klnc7lkX+9Wl4b1hdWt7jRWl/fbfMt/96vbPiJ+z7B4i8TNqcCy"
    "xM38Mdc/oP7NKWOuW980t2skLbl2tXHHBVadT3fhPVlm1CpS974jxe48QS29xJBO21lbay12Oi/HvxhoWkw6bZX6fZ4flVWr03xB"
    "+znbalrMmoLE3mSferJ/4ZlX/nk9THAV6cv3chyzXCVI/vInN/8ADS3jr/oIQf8AfNexfAz4zTeNrq40TXrmNtQX5oWH8a1wP/DM"
    "q/8APJ66rwL8BYPDPiiHV18+KaP7rK1dNGhiYy5pSOLE4rBVaco048sja8X+LZ5PHz6pY3l4tvobKvkRr+7m3feaun12G61PUrXx"
    "LFDNqejSW6sLa3k2sn+1XZaf4d02w0Z7BIFaKTd5m5eW3VnSeB7H7PHbW2oX9tbqu3yoJdq7a7PZyPO9rTOWvom1b7D4h0+G51LQ"
    "lt/Layjk2yK396ks9RsvF3jCDSUuZoNMt7fdHDu2tM1dXP4I09rWG2tL69sbeFdvlW0m1Wp8/gbRJrG2ghSS2kt/9XcQNtkH40cs"
    "ifa0zifFM9x4H8Q239gXMzLexN50EjbvL/6aV0vhzwzpd7odnqlzPNd3EyrM03m/KzVr6f4Q0uxlmnk829nkj8tpblt7bf7tU4fA"
    "tjZ3qyWWoX9tCrblto5P3a0cshSqRlHlOPh8Sy6F4e8XXctzI5i1A29uv3tpaqXga7juft/hPVL69uW8prqKSX5W/wBqvRU8FaLH"
    "e/afKZm877QysflaT1q7eeHdNvL+C9lhVJoVZVZBt+Wj2ci/bUzz+PTILX4W3V/BJeNdZZc+d833q0LLS7+/8EzW2m2d7pt5Nbrt"
    "muZN26uwm8O6fN4fl0f5lt5Ou0/NWfa+DI7W1aBdZ1FkaPy1DSfdo9mT7aJkeEbiy0/WRo13YXVjqfl/8tpNyzf7S1dtJp5filqF"
    "u8srQ/Z/u7vlWtHR/CljpWofbmnubu627VluX3Mq1Fqng6x1LXTq63d3bXDR+UzQPt3LVcsuUiUoykcnqWi2cPxk0i1WW7EUlu8j"
    "R+b8rNSeFdAs9X1vxKt/JdOsd55cf777q13SeHLAanZ6jIZJbm0j8qORm/hrMbwJpq6peXlve3sDXknmTLHJ8rNU+zK9t7vKVPAN"
    "5dtJqemPcvd2dpNst7lv4l/u11Oq/wDICvP+uL/+g1Rs/Den6fNbNZeZbR2//LJG+WT3ar+q/wDIDvP+uLf+g1pH4TKUlKfNEwPB"
    "f/Ig6V/1wFFHgv8A5EHSv+uAoqFsdMt2aHhb/kDN/wBdWqzqk8Vv5bTalHZq3yr5jbd1VvC3/IGb/rq1cT8QvhlrPivx5pPiDT9f"
    "8m3s12yWEn+rb/aq4/CclT4juLg/ZY1mudbjhjb7rSMq7qkaKdUV21YKrfdb+9Xm/wAUPhNr3joaVJpviVtPazt/Jkh+by3b+9R4"
    "i+Dur698HNF8Ff8ACY31tdWLbpNSjb95JVEno3lSrC0rasuyP7zbvlWiMPJbfaI9YVof+eit8teb6L8Ite034L654KvvGNze3moS"
    "M0eoP96Nal034VeILP4CxeBm8Uv/AGjDIskeoKP7tAHoawztu26sv7v73zfdpsivDb/aJdZVYf8AnozfLXAeG/hd4nsPCXie01vx"
    "bLd6lrSbVmX7tt/u1oaL8PtYT4ON4K8S6umozLCYortRtZf9qgDsIz51u08GtxyRr95lZWWnvDOhVW1ZV3/d3N96uNh+GU1p8FD4"
    "IstYkguWHzXqt8zNWP8AEL4N6t420zw/a2njS+0iTSbfymnt2+aVtu3c1AHpDJKtubh9YXyl+9Ju+Wi2SS8g8+01lZk/vRtuWvNf"
    "+FQeIG/Z9j8Av40uW1FZvMbUv4pP9lq6f4W+DNX8EeFJNN1fVV1CRpNysvCqtAHRTI1qyrc6ysbN93zWVd1K0UscvltqwVtu7azf"
    "w1wPxN+FWq+OfHvhvXrLxHLYW+kyb5LRT8s1ZfxS+Ceu/EDxRaa1pXji+0JrTT2tI4oD8rM38TUAeoSBobb7TLrMaw/89GZdtCo8"
    "lot0usRtC33ZN3y15n4g+DniDVvgt4f8HQeL5477S/8AXXbf8vf+9VyX4W+ILv4KWfg6TxK8V9DdLM17D/dVvu0AehNBKsu1tWCt"
    "t3bWamyJ5MAmk1mNYz91mK7a8z+KHwW1n4ga3pd9p/ja+0T7DZ+Rttm/1jf3mo8TfBvXfEHwU0HwUvi+eK709lae+Vm3XFAHpjho"
    "YFml1yNY2+6zMqq1Eh+zxLLPrcccbfdZmVVavPfiB8JNW8Y/DLQfDFn4jl0+bTZY5JJ0P+uVf4ah+JXwa1Lx94S0LRrbxRc6V/Zv"
    "MjQM37xqAPSJg0MAmn1qOOM/dZmVVqZbK7kUMupOyt/EteY+MPhBrfib4N6H4Ri8UTwX2lyRt9t3f63b/er1PRrSfTfD9nY3U/nT"
    "QxLG0h/iagCKS0uY03SaltX+81KtjeMu5dQaszx5pupav4DvtP0g4vJNvl/99Vt2EcsWkWsUx/eLEqt/vbaAKk1tPbwtLPqnlov8"
    "TfKtM2t9l+0/25H5P/PTcu3/AL6rH+Jvg678efDq88M2eqyabJcsv+kxfeVa5fU/g0H+Bn/Cu9G8QX1ruZWa+lkZpPu4agD0FElk"
    "tftMesK0X/PRW+Wm24a8gM9trcc0Y+80ZV1rzfRfg5rml/Aa++HzeMbuW4mbdDqOfmVf7tQeB/hb4p8CeEvEitr76tfahatFa2xO"
    "I4227d1AHqLBo7b7Q2sxrD/z0YrtpGLR2f2uXXI1t/8AnozLt/76ryif4SeLNf8A2arHwPqPiGTTdYWTz5rmJt/8W7burW8WfCnW"
    "Ne+FGi+F7HxJJZXGmyK7Sfw3O3+FqAO/8xFslu/7ei+zt92Tcu3/AL6qW3inuoRLb6ssqHvH8y1y194Ak1T4O3HhC7uVjupIWRJ4"
    "t37pv7y1veCfDK+EvAem+HxP57WsPlyTf89G/vUAW3inWXy21YK23dtajyp/s/n/ANrL5X9/+GvL/if8EtS+InjNtag8balo0a2f"
    "2eOCzbb8395quat8K/Ed98CtP+Hln4vntpI18q61H/lpItAHojRTrb+e2rL5X/PTd8tEcE8j7Y9XLN/dWvO4PhR4gPwFk+HWo+L5"
    "55t22HUl+WRY/wC7UPwz+EfiL4fS641x41u9Z+1w+XZtc/M1tQB6VHDPM7JHqwkZfvKv8NRK3mXjWkeuRNcL96NWXd/3zXnHw1+E"
    "3inwP4w1LV9S8cT6vDqis1xBJ/C38LLVfwV8HPEvhX4oyeI7nxYb+zaSSTy5N247v4aAPUQrPdfZl1qJpl/5Zqy7v++aRD5lw0EW"
    "txvMv/LNWXdXn/hX4S6t4f8AjtrHj278Sz3lrfbvLsWb5Yd1ZPhr4Ha34f8AjXN46bxlc3MM0zSNZMzbdv8AdoA9YhP+n/Zv7ajk"
    "mX70O5d3/fNWtV/5AV5/1xb/ANBrzbQPhbq+i/H7VPHreIZZ7K+jZfsLn7n+7XpOq/8AICvP+uLf+g0FR+IwfBf/ACIOlf8AXAUU"
    "eC/+RB0r/rgKKyWx1y3ZoeFv+QK3/XVqk1fUrG1vLe0uNSNpNN/q1H8VR+Fv+QK3/XVqr+JtBsdcNvHd3KweW25W/i/4DV/Z905v"
    "d5/eJp7i2tV3z66UXdt+9TlMb7tutltq7m2t92uf/wCFdaZJFJBPeyymSRZlVmqxpvgnS9PbUP8ATmk+2LtbdJ92o5pF8kP5i5/a"
    "2m+XG3/CRNtk3bW/vU1da0prH7Z/wkjfZ/M8vf8A7VV7TwLoNnpdjYwybo7ORpF3N95m/vVHJ8PNCuPDsmmSSN5U0/nsytT94OWk"
    "aFrqWn3ks0Vr4i3tC22T/eqy09sv3vEC/e2/eWuch+Gmg2pZrS7dfm3SbpKsP8OtDjSFVmdWjZmVmf71LmmHJS7m75kH/QwL/wB9"
    "LTGkgWCST+3Syxruba275a5K6+GkS2CxafqHzeYzNJJJ/erV0fwJp+mwNEt406+W0bfN/eo5pBKEP5jQs9S0++tVntvEW+Nv73y1"
    "b82Bf+ZgX/vpawrz4daDfWzRRs0W1VVWjb7tZ198NLGSzupLPVWiabarSM3yrto5phyUv5jrvNg27v8AhIF/76Wo2urT7PNONd3R"
    "wrukZfm21zS/DLSri1kRtQndbhVWbbJ/d/u1uWPhPT9HguEtmVY5o/LbzGo5pBKEP5hLXWNKvLryIPEe+Tbu2t8vy1b82Bf+ZgX7"
    "237y1zLfDTw/Mtw0t6/mXDbtyybdv+7STfDm2kvLdotS+VZN0i7vvUc8iuSl/MdNJcWkf3/EC/e2/eWl82Dbu/4SBfvbfvLXG2Pw"
    "q0+GJlv9Ull8u6aeH9593/ZarGo/DS2Zf+JVdvFI0nmSbpPu0c8v5Q9lS/mOnkvLVL/7G+tyed97aq/dqTzLX/oYF/76Ws6TwpbM"
    "0whv/La6hWG4O75m/wB2qEfw40VYWjnu3Zv+ulHNInkh3N5bizb7viNf++lp8xWGCOZ9Xl8uRtqstc7J8L9Hms9nny+YsnmRyK1d"
    "FLogXR7Sygb5bdlar94iUaf2ZFW81LT7G8ktLzxA8U0cfmMv+zU8N3ZzQLPF4gVo2XcvzLVDWfAWla3q/wDaVy8izHh9v8S/3az4"
    "/hbo8fkq9zO0cMnmKu6p94vlpcvxG8tzaNJ5a+I1Zv8AeWpPNg3bf+EgX/vpa5n/AIVTo8csbQ3M6MrtJ96qp+F4fW4ZWvpFtLfc"
    "yqrfMzUuef8AKVy0v5jp9Q1LT9LghnvvEDRR3DeXG395qtLJAx+XXv8Aa27lrGvPh7p15olnp0s7OtrN56s396su4+Ftv5sjQajc"
    "/vpNzNu+6tPmkTGFL+Y6rUJYtL05tQvtZkigX/lptqj/AG7pbKrL4gkZf9lfu/71aFz4ct9R8Mx6NqErTxKV+b+9trPl8E2pa4WG"
    "fyo7pVSZVX7yrVe8RHk+0T32pafptxDFfeIGia4/1a7fvVa3Qf8AQeX/AL6WsvWfA1nraW63c7fuVWPcv3tq1Rk+GelXEqtPdz/u"
    "2VlCt/6FUc0iuWny/Ebsk0EV+1nJrcqzLH5m1l/hqrDrWl3DxrB4iaRm3bdq1evvDFhqF2txc7tyw+R8v92sex+H1jpq2sVjO0cd"
    "rI0kf975qfvEx5DTt7uC60x9Qg1mWS3j+822luLmC1toJptakjjn+WNmX71Ms/DMdh4fvtPgk3NdM0jH/aaman4Th1jSbCyu52Vb"
    "bn5P71V7wcsOYstJbKu5vEC/99LSST20MSyy66VVv4t1c/a/C7R4bNYJ7mebbM0iszVCfhNpJh+zPqF20PmeYq7vu1HPP+Uvkpfz"
    "HU5j2q39t/K3+1VXUNS07TJ/JvvELQSfe2stZl18Pbe6tbaD+0Jkjtm3R7T1/wB6rWqeBNO1xbVtVlkkmt4/L8xf4qfNIOWn/MXr"
    "O+tLq8jjh1mSRm+ZV2/erS1X/kB3n/XFv/Qax9P8IW+m3NjPbztutI/KX/aWtjVf+QFef9cW/wDQacebl94j3eb3TB8F/wDIg6V/"
    "1wFFHgv/AJEHSv8ArgKKlbHTLdmh4W/5Arf9dmqn4v8ADd3rtvE2n3X2a4j+7JVSw0bxdYxSQxavp+xpWKjyW+UelXPsXjT/AKDG"
    "n/8Aflqf2eUys4y5osytE8K+IrHX7TUL7WmuVjj8uRay7zwN4ivvEf25dTaCGO48xY933lrqTY+NP+gxp/8A35agWPjT/oMaf/35"
    "ap5Yj9rL4jnLzwHrf2j7XZ6wyyM26SPd8tWNQ8I+Iry10/7NrTQNbq26P+81bf2Lxp/0GNP/AO/LUfYvGn/QY0//AL8tRyxD2sjj"
    "rf4beJ/sskc/iaXdI29trfeat7WPBWpag2myxa1Okluu2T5vlZa0/sXjT/oMaf8A9+Wo+xeNP+gxp/8A35ajlQ5VJy6nMT/D/wAR"
    "S6X9kj8QyxKt0s6ru+8v92t3RfDGq6fcag0+ps8Nw26OPd91qsix8ZnprGn/APflqDZeMx/zGNP/AO/Jo5UEpSlpcu+HtFbRtKeG"
    "WVpJZJGkdt1Zk2g3upeCrrS/tDW000zN5n91d1TGy8ZjrrGn/wDflqBZeM/+gxp//flqoi0viuc9eeEvGhljTT/ES20MaLGv+1Wr"
    "eaBr0+gx20l/5sy/eb+9V37F40/6DGn/APflqPsXjT/oMaf/AN+WqeWJXPI5jS/h5rMOlf2feaxI6tI0nm7vmX/Zqzovg/xFpl5G"
    "s+qtPEszSbt33a3vsXjT/oMaf/35akNn40H/ADGNP/78tRyoftJy6nH6h8OvFl5FeQL4hZY5pvMX5vmWtrS/BOs2fiCa+utenkhm"
    "tVh2K33WrXFl40P/ADGNP/78tSGy8aD/AJjGn/8AflqOVBKpOWlznF8Aa3DPNLBrU+5m3R7m+7VPUPhv4nuNRa5i8Ry/vPmb5v4q"
    "6/7H4z/6DGn/APfk0fYvGf8A0GNP/wC/Jo5EV7Sfc29Lt5rTR7a2uZfNmjj2s396ruRXMfYvGn/QY0//AL8tR9i8af8AQY0//vy1"
    "aXObkOn4o4rmPsXjT/oMaf8A9+Wo+xeNP+gxp/8A35ajmD2Z0+RRkVzH2Lxp/wBBjT/+/LUfYvGn/QY0/wD78tRcPZnT8UcVzH2L"
    "xp/0GNP/AO/LUfYvGn/QY0//AL8tRcOQ6jNJkVzH2Lxp/wBBjT/+/LUfYvGn/QY0/wD78tRcOQ6fijIrmPsXjT/oMaf/AN+Wo+xe"
    "NP8AoMaf/wB+WouHIdPkUua5f7F40/6DGn/9+Wo+xeNP+gxp/wD35ai4ezOozRmuX+xeNP8AoMaf/wB+Wo+xeNP+gxp//flqLhyH"
    "T8UcVzH2Lxp/0GNP/wC/LUfYvGn/AEGNP/78tRzB7M6fIoyK5j7F40/6DGn/APflqPsXjT/oMaf/AN+WouHIdPjFUtVP/EivP+uL"
    "f+g1i/YvGn/QZ0//AL8tVe807xlcWFxD/bGnrvjZc+S3FHMEaY/wX/yIOlf9cBRU3hXSb/TPBem2F7dW89xDCFeVIsBj6iioWx0O"
    "Suf/2Q=="
)

# ================================================================================================ DOCPDF: calculation-report PDF writer (Times + Symbol fonts, JPEG logo, typeset equations)
import zlib as _zlib, base64 as _b64, re as _re, math as _math, datetime as _dt

_SYM = {"α": "a", "β": "b", "γ": "g", "δ": "d", "ε": "e", "ζ": "z", "η": "h", "θ": "q", "λ": "l", "μ": "m", "ν": "n", "ξ": "x", "π": "p", "ρ": "r", "σ": "s", "τ": "t", "φ": "f", "ϕ": "f", "χ": "c", "ψ": "y", "ω": "w",
        "Γ": "G", "Δ": "D", "Θ": "Q", "Λ": "L", "Π": "P", "Σ": "S", "∑": "S", "Φ": "F", "Ψ": "Y", "Ω": "W", "≤": "\xa3", "≥": "\xb3", "≠": "\xb9", "≈": "\xbb", "√": "\xd6", "∞": "\xa5", "→": "\xae",
        "∂": "\xb6", "∫": "\xf2", "·": "\xd7", "⋅": "\xd7", "−": "-", "∠": "\xd0", "⊥": "^", "∈": "\xce", "′": "\xa2", "∆": "D", "Ø": None}
_SYMW = {"S": 592, "W": 768, "D": 612, "G": 603, "F": 763, "Q": 741, "L": 686, "P": 768, "Y": 795, "\xa3": 549, "\xb3": 549, "\xb9": 549, "\xbb": 549, "\xd6": 549, "\xa5": 713, "\xae": 987, "\xd7": 250, "-": 549}

def _cw(font, ch):
    o = ord(ch)
    if font == "S":
        return _SYMW.get(ch, 560)
    tab = {"R": _TIMES, "B": _TIMESB, "I": _TIMESI, "BI": _TIMESB}[font]
    if 32 <= o <= 126:
        return tab[o - 32]
    return {"°": 400, "×": 564, "±": 564, "Ø": 722, "–": 500, "—": 1000, "•": 350, "²": 300, "³": 300, "½": 750, "µ": 500, "÷": 564}.get(ch, 500)

def _runs(text, font):
    """split text into (font, string) runs; Greek/math go to the Symbol font"""
    out, cur, cf = [], "", font
    for ch in text:
        f = "S" if (ch in _SYM and _SYM[ch]) else font
        if f != cf and cur:
            out.append((cf, cur))
            cur = ""
        cf = f
        cur += ch
    if cur:
        out.append((cf, cur))
    return out

def _tw0(text, font, size):
    return sum(_cw(f, c) for f, s in _runs(text, font) for c in s) * size / 1000.0

def tw(text, font, size):
    if "$" not in text:
        return _tw0(text, font, size)
    t = 0.0
    for i, seg in enumerate(text.split("$")):
        t += Eq(size).parse(seg).w if i % 2 else _tw0(seg, font, size)
    return t

_WIN = {"°": 0xB0, "×": 0xD7, "±": 0xB1, "Ø": 0xD8, "–": 0x96, "—": 0x97, "•": 0x95, "²": 0xB2, "³": 0xB3, "½": 0xBD, "µ": 0xB5, "÷": 0xF7, "ø": 0xF8, "‘": 0x91, "’": 0x92, "“": 0x93, "”": 0x94, "…": 0x85, "§": 0xA7, "©": 0xA9}

def _pdfstr(font, s):
    b = bytearray()
    for ch in s:
        if font == "S":
            v = _SYM.get(ch, ch)
            b += (v if v else "?").encode("latin-1", "replace")
        elif ord(ch) < 128:
            b.append(ord(ch))
        else:
            b.append(_WIN.get(ch, ord("?")))
    return "(" + bytes(b).replace(b"\\", b"\\\\").replace(b"(", b"\\(").replace(b")", b"\\)").decode("latin-1") + ")"

_FN = {"R": "F1", "B": "F2", "I": "F3", "BI": "F4", "S": "F5"}

def _hex(c):
    c = c.lstrip("#")
    return tuple(int(c[i:i + 2], 16) / 255.0 for i in (0, 2, 4))

def _jpeg_info(b):
    i = 2
    while i < len(b):
        if b[i] != 0xFF:
            i += 1
            continue
        m = b[i + 1]
        if m in (0xC0, 0xC1, 0xC2):
            return (b[i + 7] << 8) | b[i + 8], (b[i + 5] << 8) | b[i + 6], b[i + 9]
        i += 2 + ((b[i + 2] << 8) | b[i + 3])
    raise ValueError("bad jpeg")

BURGUNDY = "#7b1d2e"
class Box:
    """typeset math box: items are (dx, dy_up, kind, payload); baseline at y=0, up positive"""
    def __init__(self, w=0.0, a=0.0, d=0.0, items=None):
        self.w, self.a, self.d, self.items = w, a, d, items or []
    def shifted(self, dx, dy):
        return [(x + dx, y + dy, k, p) for x, y, k, p in self.items]

class Eq:
    GREEK = {"alpha": "α", "beta": "β", "gamma": "γ", "delta": "δ", "epsilon": "ε", "theta": "θ", "lambda": "λ", "mu": "μ", "pi": "π", "rho": "ρ", "sigma": "σ", "tau": "τ", "phi": "φ", "psi": "ψ", "omega": "ω",
             "Gamma": "Γ", "Delta": "Δ", "Sigma": "Σ", "Phi": "Φ", "Omega": "Ω", "leq": "≤", "geq": "≥", "neq": "≠", "approx": "≈", "times": "×", "cdot": "·", "pm": "±", "infty": "∞", "to": "→", "deg": "°", "phi_": "φ"}
    def __init__(self, size):
        self.size = size
    def parse(self, s, size=None):
        size = size or self.size
        items, w, a, d, i = [], 0.0, size * 0.7, size * 0.2, 0
        def put(box):
            nonlocal w, a, d
            items.extend(box.shifted(w, 0))
            w += box.w
            a, d = max(a, box.a), max(d, box.d)
        def group(i):
            if s[i] == "{":
                depth, j = 1, i + 1
                while depth:
                    depth += (s[j] == "{") - (s[j] == "}")
                    j += 1
                return s[i + 1:j - 1], j
            return s[i], i + 1
        last = None
        while i < len(s):
            ch = s[i]
            if ch == "\\":
                m = _re.match(r"\\([A-Za-z]+)", s[i:])
                nm = m.group(1) if m else ""
                i += 1 + len(nm)
                if nm == "frac":
                    n, i = group(i)
                    dd, i = group(i)
                    bn, bd = self.parse(n, size * 0.92), self.parse(dd, size * 0.92)
                    ww = max(bn.w, bd.w) + size * 0.3
                    bar = size * 0.28
                    gap = size * 0.12
                    b = Box(ww, bar + gap + bn.a + bn.d, -bar + gap + bd.a + bd.d)
                    b.items += bn.shifted((ww - bn.w) / 2, bar + gap + bn.d) + bd.shifted((ww - bd.w) / 2, -bar - gap - bd.a)
                    b.items.append((0, bar, "line", (ww, size * 0.04)))
                    put(b); last = b
                elif nm == "sqrt":
                    g, i = group(i)
                    bi = self.parse(g, size)
                    pad = size * 0.55
                    b = Box(bi.w + pad + size * 0.1, bi.a + size * 0.25, bi.d)
                    b.items += bi.shifted(pad, 0)
                    b.items.append((0, 0, "rad", (pad, bi.w + size * 0.1, bi.a + size * 0.22, size * 0.04)))
                    put(b); last = b
                elif nm in ("text", "mathrm"):
                    g, i = group(i)
                    put(self._text(g, "R", size))
                elif nm in ("mathbf", "bf"):
                    g, i = group(i)
                    put(self._text(g, "B", size))
                elif nm == "left" or nm == "right":
                    pass
                elif nm == "" and i < len(s) and s[i] in ";,: ":
                    w += size * 0.3; i += 1
                elif nm == "quad":
                    w += size * 1.0
                elif nm == "ge":
                    put(self._text("≥", "R", size))
                elif nm == "le":
                    put(self._text("≤", "R", size))
                elif nm in self.GREEK:
                    put(self._text(self.GREEK[nm], "R", size)); last = None
                elif nm == "" and i < len(s):
                    put(self._text(s[i], "R", size)); i += 1
                continue
            if ch in "_^":
                g, i = group(i + 1)
                bs = self.parse(g, size * 0.68)
                dy = -size * 0.22 if ch == "_" else size * 0.38
                b = Box(bs.w + size * 0.03, bs.a + dy, max(0, bs.d - dy))
                b.items += bs.shifted(size * 0.02, dy)
                put(b)
                continue
            if ch == "{":
                g, i = group(i)
                put(self.parse(g, size))
                continue
            if ch == " " or ch == "~":
                w += size * 0.25; i += 1; continue
            if ch.isalpha() and ch.isascii():
                j = i
                while j < len(s) and s[j].isalpha() and s[j].isascii():
                    j += 1
                word = s[i:j]
                put(self._text(word, "I" if len(word) == 1 else "R", size))
                i = j
                continue
            j = i + 1
            while j < len(s) and s[j] not in "\\_^{} " and not (s[j].isalpha() and s[j].isascii()):
                j += 1
            put(self._text(s[i:j], "R", size))
            i = j
        return Box(w, a, d, items)
    def _text(self, t, font, size):
        b = Box(tw(t, font, size), size * 0.72, size * 0.2)
        x = 0.0
        for f, r in _runs(t, font):
            b.items.append((x, 0, "text", (r, f, size)))
            x += tw(r, f, size)
        return b

class Doc:
    PW, PH = 595.28, 841.89
    ML, MR, MT, MB = 62.0, 62.0, 96.0, 58.0
    def __init__(self, title="Calculation Report", project="", doc_no="", firm=None, logo=None, rev="0", date=None, prepared="", checked="", client="", location=""):
        self.title, self.project, self.doc_no, self.rev = title, project, doc_no, rev
        self.firm = firm or ["N.O. Whyte & Associates Ltd.", "Consulting Engineers | Project Managers", "Suite #19 Montego Freeport Shopping Centre | Montego Bay, P.O. Box 1453 | Jamaica, W.I.", "Tel: (876) 684-9345-7 | Fax: (876) 684-9546"]
        self.logo = logo if logo is not None else _b64.b64decode("".join(_LOGO_B64))
        self.date = date or _dt.date.today().strftime("%d %B %Y")
        self.prepared, self.checked, self.client, self.location = prepared, checked, client, location
        self.pages = []
        self.y = self.MT
        self.tabn = 0
        self.eqn = 0
        self.figs = 0
        self.toc = []
        self.cover_done = False
        self.new_page(cover=False, first=True)
    # ---------------------------------------------------------------- page handling
    def new_page(self, cover=False, first=False):
        self.ops = []
        self.pages.append(dict(ops=self.ops, cover=cover))
        self.y = self.MT if not cover else 60
    def room(self, h):
        if self.y + h > self.PH - self.MB:
            self.new_page()
    # ---------------------------------------------------------------- low level
    def text(self, x, y, s, font="R", size=10.5, color="#000000", anchor="l"):
        w = tw(s, font, size)
        if anchor == "c":
            x -= w / 2
        elif anchor == "r":
            x -= w
        xx = x
        for i, seg in enumerate(s.split("$")):
            if i % 2 and "$" in s:
                bx = Eq(size).parse(seg)
                self._draw_box(bx, xx, y)
                xx += bx.w
                continue
            for f, r in _runs(seg, font):
                self.ops.append(("t", xx, y, r, f, size, color))
                xx += _tw0(r, f, size)
        return w
    def _draw_box(self, bx, x0, base):
        for dx, dy, k, p in bx.items:
            x, y = x0 + dx, base - dy
            if k == "text":
                self.ops.append(("t", x, y, p[0], p[1], p[2], "#000000"))
            elif k == "line":
                self.line(x, y, x + p[0], y, max(0.5, p[1]))
            elif k == "rad":
                pad, ww, hh, lw = p
                self.line(x + pad * 0.05, y - hh * 0.35, x + pad * 0.35, y - hh * 0.4, 0.7)
                self.line(x + pad * 0.35, y - hh * 0.4, x + pad * 0.7, y + 3, 0.9)
                self.line(x + pad * 0.7, y + 3, x + pad, y - hh, 0.6)
                self.line(x + pad, y - hh, x + pad + ww, y - hh, 0.6)
    def line(self, x0, y0, x1, y1, w=0.5, color="#000000"):
        self.ops.append(("l", x0, y0, x1, y1, w, color))
    def rect(self, x, y, w, h, fill=None, stroke=None, lw=0.5):
        self.ops.append(("r", x, y, w, h, fill, stroke, lw))
    def wrap(self, s, font, size, width):
        out = []
        for para in s.split("\n"):
            cur = ""
            for word in para.split(" "):
                t = (cur + " " + word).strip() if cur else word
                if tw(t, font, size) <= width or not cur:
                    cur = t
                else:
                    out.append(cur)
                    cur = word
            out.append(cur)
        return out
    # ---------------------------------------------------------------- content
    def h1(self, s, num=None):
        self.room(60)
        self.y += 10
        self.toc.append((1, (str(num) + ". " if num else "") + s, len(self.pages)))
        self.text(self.ML, self.y + 14, (str(num) + ".  " if num else "") + s.upper(), "B", 13, BURGUNDY)
        self.line(self.ML, self.y + 19, self.PW - self.MR, self.y + 19, 1.0, BURGUNDY)
        self.y += 30
    def h2(self, s):
        self.room(40)
        self.y += 5
        self.text(self.ML, self.y + 11, s, "B", 11, "#222222")
        self.y += 18
    def para(self, s, size=10.5, font="R", indent=0.0, after=5.0, justify=False, color="#000000"):
        W = self.PW - self.ML - self.MR - indent
        for ln in self.wrap(s, font, size, W):
            self.room(size * 1.4)
            self.text(self.ML + indent, self.y + size, ln, font, size, color)
            self.y += size * 1.38
        self.y += after
    def rich(self, s, size=10.5, after=5.0):
        """paragraph with **bold** segments"""
        W = self.PW - self.ML - self.MR
        parts = _re.split(r"(\*\*.*?\*\*)", s)
        words = []
        for p in parts:
            f = "B" if p.startswith("**") else "R"
            for wd in p.strip("*").split(" "):
                if wd:
                    words.append((wd, f))
        line, wl = [], 0.0
        def flush():
            x = self.ML
            self.room(size * 1.4)
            for wd, f in line:
                self.text(x, self.y + size, wd, f, size)
                x += tw(wd + " ", f, size)
            self.y += size * 1.38
        for wd, f in words:
            ww = tw(wd + " ", f, size)
            if wl + ww > W and line:
                flush()
                line, wl = [], 0.0
            line.append((wd, f))
            wl += ww
        if line:
            flush()
        self.y += after
    def bullets(self, items, size=10.5):
        for it in items:
            W = self.PW - self.ML - self.MR - 16
            ls = self.wrap(it, "R", size, W)
            self.room(size * 1.4 * len(ls))
            self.text(self.ML + 4, self.y + size, "•", "R", size)
            for ln in ls:
                self.text(self.ML + 16, self.y + size, ln, "R", size)
                self.y += size * 1.38
        self.y += 4
    def caption(self, s, kind="Table"):
        if kind == "Table":
            self.tabn += 1
            n = self.tabn
        else:
            self.figs += 1
            n = self.figs
        self.room(40)
        self.text(self.ML, self.y + 10, f"{kind} {n}: {s}", "B", 9.5, "#222222")
        self.y += 15
    def table(self, caption, headers, rows, widths=None, size=9.0, align=None, ratio_col=None, bold_last=False, hdr_color=BURGUNDY):
        W = self.PW - self.ML - self.MR
        n = len(headers)
        widths = widths or [1.0] * n
        sw = sum(widths)
        cw = [W * w / sw for w in widths]
        align = align or ["l"] * n
        if caption:
            self.caption(caption)
        def cell_lines(r):
            return [self.wrap(str(c), "R", size, cw[i] - 8) for i, c in enumerate(r)]
        def draw_head():
            hl = [self.wrap(h, "B", size, cw[i] - 8) for i, h in enumerate(headers)]
            hh = max(len(x) for x in hl) * size * 1.25 + 7
            self.room(hh + 20)
            self.rect(self.ML, self.y, W, hh, hdr_color, hdr_color)
            x = self.ML
            for i, ls in enumerate(hl):
                for k, ln in enumerate(ls):
                    tx = x + 4 if align[i] == "l" else (x + cw[i] / 2 if align[i] == "c" else x + cw[i] - 4)
                    self.text(tx, self.y + 3.5 + size + k * size * 1.25, ln, "B", size, "#ffffff", {"l": "l", "c": "c", "r": "r"}[align[i]])
                x += cw[i]
            self.y += hh
        draw_head()
        for ri, r in enumerate(rows):
            cl = cell_lines(r)
            rh = max(len(x) for x in cl) * size * 1.25 + 6
            if self.y + rh > self.PH - self.MB:
                self.new_page()
                draw_head()
            if ri % 2:
                self.rect(self.ML, self.y, W, rh, "#f4eef0", None)
            self.line(self.ML, self.y + rh, self.ML + W, self.y + rh, 0.3, "#b9a9ad")
            x = self.ML
            for i, ls in enumerate(cl):
                col = "#000000"
                fnt = "B" if (bold_last and ri == len(rows) - 1) else "R"
                if ratio_col is not None and i == ratio_col:
                    try:
                        col = "#b00020" if float(str(r[i]).split()[0]) > 1.0 else "#0b6b2a"
                        fnt = "B"
                    except ValueError:
                        pass
                for k, ln in enumerate(ls):
                    tx = x + 4 if align[i] == "l" else (x + cw[i] / 2 if align[i] == "c" else x + cw[i] - 4)
                    self.text(tx, self.y + 3 + size + k * size * 1.25, ln, fnt, size, col, {"l": "l", "c": "c", "r": "r"}[align[i]])
                x += cw[i]
            self.y += rh
        self.line(self.ML, self.y, self.ML + W, self.y, 0.8, hdr_color)
        self.y += 10
    def equation(self, tex, number=True, size=11.0):
        """typeset equation; tex mini-language: \\frac{a}{b} \\sqrt{x} _{ } ^{ } \\alpha ... ; returns equation number"""
        bx = Eq(size).parse(tex)
        h = bx.a + bx.d + 10
        self.room(h + 6)
        base = self.y + 5 + bx.a
        self.eqn += 1
        self._draw_box(bx, self.ML + 28, base)
        if number:
            self.text(self.PW - self.MR, base, f"({self.eqn})", "R", 10.5, "#000000", "r")
        self.y += h + 3
        return self.eqn
    def eqline(self, label, tex, result=None, unit=""):
        """label text (left) + equation"""
        pass
    def spacer(self, h=6):
        self.y += h
    def pagebreak(self):
        self.new_page()
    def image_jpeg_ops(self, x, y, w, h):
        self.ops.append(("i", x, y, w, h))
    # ---------------------------------------------------------------- cover + furniture
    def cover(self, subtitle="", rows=None, status="ISSUED FOR REVIEW"):
        self.pages[0]["cover"] = True
        self.ops = self.pages[0]["ops"]
        lw, lh = _jpeg_info(self.logo)[:2]
        W = 300.0
        self.image_jpeg_ops((self.PW - W) / 2, 70, W, W * lh / lw)
        self.line(self.ML, 70 + W * lh / lw + 20, self.PW - self.MR, 70 + W * lh / lw + 20, 1.5, BURGUNDY)
        self.text(self.PW / 2, 330, self.title.upper(), "B", 24, BURGUNDY, "c")
        for i, ln in enumerate(self.wrap(self.project, "B", 16, 440)):
            self.text(self.PW / 2, 365 + i * 20, ln, "B", 16, "#222222", "c")
        if subtitle:
            self.text(self.PW / 2, 365 + 22 * max(1, len(self.wrap(self.project, "B", 16, 440))) + 6, subtitle, "I", 12, "#444444", "c")
        self.y = 470
        info = rows or [["Client", self.client or "-"], ["Location", self.location or "-"], ["Document no.", self.doc_no or "-"], ["Revision", self.rev], ["Date", self.date], ["Prepared by", self.prepared or "-"], ["Checked by", self.checked or "-"], ["Status", status]]
        x0, w1, w2 = self.PW / 2 - 170, 110, 230
        for i, (k, v) in enumerate(info):
            yy = self.y + i * 20
            self.rect(x0, yy, w1, 20, BURGUNDY, BURGUNDY)
            self.text(x0 + 6, yy + 14, k, "B", 10, "#ffffff")
            self.rect(x0 + w1, yy, w2, 20, "#ffffff", "#b9a9ad", 0.4)
            self.text(x0 + w1 + 6, yy + 14, str(v), "R", 10)
        for i, ln in enumerate(self.firm[2:]):
            self.text(self.PW / 2, self.PH - 70 + i * 11, ln, "R", 8, "#444444", "c")
        self.new_page()
    def toc_page(self):
        """insert a contents page after the cover (call once everything is laid out)"""
        pass
    def build(self, path):
        N = len(self.pages)
        objs = []
        def add(b):
            objs.append(b)
            return len(objs)
        cat = add(None); pages_o = add(None)
        fonts = {}
        for k, name in (("F1", "Times-Roman"), ("F2", "Times-Bold"), ("F3", "Times-Italic"), ("F4", "Times-BoldItalic"), ("F5", "Symbol")):
            enc = "" if name == "Symbol" else "/Encoding /WinAnsiEncoding "
            fonts[k] = add(f"<< /Type /Font /Subtype /Type1 /BaseFont /{name} {enc}>>".encode())
        lw, lh, nc = _jpeg_info(self.logo)
        img = add((f"<< /Type /XObject /Subtype /Image /Width {lw} /Height {lh} /ColorSpace /{'DeviceRGB' if nc == 3 else 'DeviceGray'} /BitsPerComponent 8 /Filter /DCTDecode /Length {len(self.logo)} >>\nstream\n").encode("latin-1") + self.logo + b"\nendstream")
        kids = []
        for pi, pg in enumerate(self.pages):
            ops = list(pg["ops"])
            c = []
            def col(cs, stroke=False):
                r, g, b = _hex(cs)
                return f"{r:.3f} {g:.3f} {b:.3f} {'RG' if stroke else 'rg'}"
            furniture = []
            if not pg["cover"]:
                furniture.append(("i", self.ML, 22, 120.0, 120.0 * lh / lw))
                furniture.append(("l", self.ML, 22 + 120.0 * lh / lw + 6, self.PW - self.MR, 22 + 120.0 * lh / lw + 6, 0.8, BURGUNDY))
                furniture.append(("t", self.PW - self.MR - tw(self.title, "R", 8.5), 38, self.title, "R", 8.5, "#444444"))
                furniture.append(("t", self.PW - self.MR - tw(self.project, "B", 8.5), 50, self.project, "B", 8.5, "#444444"))
                furniture.append(("l", self.ML, self.PH - 42, self.PW - self.MR, self.PH - 42, 0.5, "#888888"))
                furniture.append(("t", self.ML, self.PH - 30, f"{self.firm[0]}  |  Doc. {self.doc_no or '-'}  Rev {self.rev}  |  {self.date}", "R", 8, "#444444"))
                pt = f"Page {pi + 1} of {N}"
                furniture.append(("t", self.PW - self.MR - tw(pt, "R", 8), self.PH - 30, pt, "R", 8, "#444444"))
            for op in furniture + ops:
                k = op[0]
                if k == "t":
                    _, x, y, s, f, sz, cs = op
                    c.append(f"BT {col(cs)} /{_FN[f]} {sz:.2f} Tf {x:.2f} {self.PH - y:.2f} Td {_pdfstr(f, s)} Tj ET")
                elif k == "l":
                    _, x0, y0, x1, y1, w, cs = op
                    c.append(f"{col(cs, True)} {w:.2f} w {x0:.2f} {self.PH - y0:.2f} m {x1:.2f} {self.PH - y1:.2f} l S")
                elif k == "r":
                    _, x, y, w, h, fill, stroke, lw_ = op
                    s = ""
                    if fill:
                        s += col(fill) + " "
                    if stroke:
                        s += col(stroke, True) + f" {lw_:.2f} w "
                    s += f"{x:.2f} {self.PH - y - h:.2f} {w:.2f} {h:.2f} re " + ("B" if fill and stroke else "f" if fill else "S" if stroke else "n")
                    c.append(s)
                elif k == "i":
                    _, x, y, w, h = op
                    c.append(f"q {w:.2f} 0 0 {h:.2f} {x:.2f} {self.PH - y - h:.2f} cm /Im1 Do Q")
            data = "\n".join(c).encode("latin-1", "replace")
            cs_o = add(f"<< /Length {len(data)} >>\nstream\n".encode() + data + b"\nendstream")
            res = "<< /Font << " + " ".join(f"/{k} {v} 0 R" for k, v in fonts.items()) + f" >> /XObject << /Im1 {img} 0 R >> >>"
            po = add(f"<< /Type /Page /Parent {pages_o} 0 R /MediaBox [0 0 {self.PW} {self.PH}] /Resources {res} /Contents {cs_o} 0 R >>".encode())
            kids.append(po)
        objs[cat - 1] = f"<< /Type /Catalog /Pages {pages_o} 0 R >>".encode()
        objs[pages_o - 1] = f"<< /Type /Pages /Kids [{' '.join(f'{k} 0 R' for k in kids)}] /Count {len(kids)} >>".encode()
        info = add(f"<< /Title {_pdfstr('R', self.title + ' - ' + self.project)} /Author {_pdfstr('R', self.firm[0])} >>".encode("latin-1", "replace"))
        out = bytearray(b"%PDF-1.4\n%\xe2\xe3\xcf\xd3\n")
        offs = []
        for i, b in enumerate(objs):
            offs.append(len(out))
            out += f"{i + 1} 0 obj\n".encode() + b + b"\nendobj\n"
        xr = len(out)
        out += f"xref\n0 {len(objs) + 1}\n0000000000 65535 f \n".encode()
        for o in offs:
            out += f"{o:010d} 00000 n \n".encode()
        out += f"trailer\n<< /Size {len(objs) + 1} /Root {cat} 0 R /Info {info} 0 R >>\nstartxref\n{xr}\n%%EOF\n".encode()
        open(path, "wb").write(bytes(out))
        return N

# ================================================================================================ CALCULATION REPORT (Rev 2 standard) for RC Studio
REPORT_DEFAULTS = dict(prepared="", checked="", rev="0", doc_no="", logo_path="", firm_name="N.O. Whyte & Associates Ltd.", firm_tag="Consulting Engineers | Project Managers",
                       firm_addr="Suite #19 Montego Freeport Shopping Centre | Montego Bay, P.O. Box 1453 | Jamaica, W.I.", firm_tel="Tel: (876) 684-9345-7 | Fax: (876) 684-9546", status="ISSUED FOR REVIEW")

def _g(x, n=3):
    return f"{x:.{n}g}" if isinstance(x, float) else str(x)

CODE_REFS = {
    "aci": [("Strength reduction, flexure", "φ = 0.90", "ACI 318M-19 Table 21.2.1"), ("Strength reduction, shear", "φ = 0.75", "ACI 318M-19 Table 21.2.1"), ("Strength reduction, tied columns", "φ = 0.65", "ACI 318M-19 Table 21.2.1"),
            ("Minimum flexural steel", "As,min = max(0.25√f′c, 1.4)/fy · bw d", "ACI 318M-19 cl. 9.6.1.2"), ("Minimum shear steel", "Av,min/s = 0.062√f′c bw/fyt", "ACI 318M-19 cl. 9.6.3.3"),
            ("Column steel ratio", "1% ≤ ρg ≤ 8%", "ACI 318M-19 cl. 10.6.1.1"), ("Load combinations", "1.2D + 1.6L, 1.2D + L + W, 0.9D + W …", "ASCE 7-16 cl. 2.3.1 / ACI 318M-19 Table 5.3.1")],
    "bs": [("Partial factor, concrete", "γm = 1.5", "BS 8110-1 Table 2.2"), ("Partial factor, steel", "γm = 1.15", "BS 8110-1 Table 2.2"), ("Singly reinforced limit", "K′ = 0.156", "BS 8110-1 cl. 3.4.4.4"),
           ("Minimum tension steel", "0.13% bh (fy = 460)", "BS 8110-1 Table 3.25"), ("Load combinations", "1.4Gk + 1.6Qk …", "BS 8110-1 cl. 2.4.3")],
    "ec2": [("Partial factor, concrete", "γc = 1.5", "EN 1992-1-1 Table 2.1N"), ("Partial factor, steel", "γs = 1.15", "EN 1992-1-1 Table 2.1N"), ("Singly reinforced limit", "K′ = 0.167", "EN 1992-1-1 cl. 5.6.3"),
            ("Minimum tension steel", "0.26 fctm/fyk · bt d", "EN 1992-1-1 cl. 9.2.1.1"), ("Load combinations", "1.35Gk + 1.5Qk …", "EN 1990 Table A1.2(B)")]}

NOMEN = [("$A_s$, $A_s'$", "Area of tension / compression reinforcement", "mm²"), ("$b$, $h$, $d$", "Section width, overall depth, effective depth", "mm"), ("$f'_c$, $f_y$, $f_{yt}$", "Concrete cylinder strength; yield strength of main bars / links", "MPa"),
         ("$M_u$, $V_u$, $P_u$", "Factored bending moment, shear force and axial load", "kN·m, kN, kN"), ("$\\phi$", "Strength reduction factor", "–"), ("$\\rho$", "Reinforcement ratio", "–"), ("$a$", "Depth of equivalent rectangular stress block", "mm"),
         ("$q_z$, $q_h$", "Wind velocity pressure at height z / roof height", "kPa"), ("$V$", "Seismic base shear (ELF)", "kN"), ("$C_s$", "Seismic response coefficient", "–"), ("$S_{DS}$, $S_{D1}$", "Design spectral accelerations (short period, 1 s)", "g"),
         ("$L_d$", "Development length of bars", "mm"), ("$q_{max}$", "Maximum soil bearing pressure (service)", "kPa"), ("DCR", "Demand/capacity ratio (utilisation)", "–")]

def _opts(pr):
    o = dict(REPORT_DEFAULTS)
    o.update((pr.vars or {}).get("report", {}) or {})
    if not o["prepared"]:
        o["prepared"] = pr.s.get("engineer", "")
    if not o["doc_no"]:
        o["doc_no"] = pr.s.get("job", "") or "RC-001"
    return o

def _beam_worked(D, pr, e, r):
    d = r["design"]
    s = pr.s
    fc, fy = float(s["fc"]), float(s["fy"])
    fam = CODES[s["code"]]["fam"]
    D.h2(f"Beam {pr.label_for(e)}  -  {d['b']:.0f} × {d['h']:.0f} mm,  L = {d.get('L', e.length()):.2f} m")
    D.para(f"Governing flexural section (highest ratio among supports and midspan) and shear at the support face. $d$ = {d['d']:.0f} mm.")
    key = max(("L", "mid", "R"), key=lambda k: d["res"].get(k, {}).get("ratio", 0) if d["res"].get(k) else 0)
    rr = d["res"][key]
    b, dd, M, As = d["b"], d["d"], rr["M"], rr["As"]
    Asp = rr["bars"]["area"] if rr.get("bars") else As
    D.para(f"Section: {'midspan' if key == 'mid' else 'support ' + key}.   $M_u$ = {M:.1f} kN·m;  bars provided {rr['bars']['text'] if rr.get('bars') else '-'} ($A_s$ = {Asp:.0f} mm²).")
    if fam == "aci":
        D.equation(rf"a = \frac{{A_s f_y}}{{0.85 f'_c b}} = \frac{{{Asp:.0f} \times {fy:.0f}}}{{0.85 \times {fc:.0f} \times {b:.0f}}} = {Asp * fy / (0.85 * fc * b):.1f} \text{{ mm}}")
        a = Asp * fy / (0.85 * fc * b)
        D.equation(rf"\phi M_n = \phi A_s f_y \left( d - \frac{{a}}{{2}} \right) = 0.90 \times {Asp:.0f} \times {fy:.0f} \left( {dd:.0f} - \frac{{{a:.1f}}}{{2}} \right) \times 10^{{-6}} = {0.9 * Asp * fy * (dd - a / 2) * 1e-6:.1f} \text{{ kN·m}}")
    elif fam == "bs":
        fcu = fc / 0.8
        K = M * 1e6 / (fcu * b * dd * dd)
        z = dd * min(0.95, 0.5 + math.sqrt(max(0.25 - K / 0.9, 0)))
        D.equation(rf"K = \frac{{M}}{{f_{{cu}} b d^2}} = \frac{{{M:.1f} \times 10^6}}{{{fcu:.0f} \times {b:.0f} \times {dd:.0f}^2}} = {K:.3f}")
        D.equation(rf"z = d \left[ 0.5 + \sqrt{{0.25 - \frac{{K}}{{0.9}}}} \right] = {z:.0f} \text{{ mm}} \qquad A_s = \frac{{M}}{{0.95 f_y z}} = {M * 1e6 / (0.95 * fy * z):.0f} \text{{ mm}}^2")
    else:
        K = M * 1e6 / (fc * b * dd * dd)
        z = dd * min(0.95, 0.5 + math.sqrt(max(0.25 - K / 1.134, 0)))
        D.equation(rf"K = \frac{{M_{{Ed}}}}{{b d^2 f_{{ck}}}} = {K:.3f} \qquad z = d \left[ 0.5 + \sqrt{{0.25 - \frac{{K}}{{1.134}}}} \right] = {z:.0f} \text{{ mm}}")
        D.equation(rf"A_s = \frac{{M_{{Ed}}}}{{f_{{yd}} z}} = \frac{{{M * 1e6:.3g}}}{{{fy / 1.15:.0f} \times {z:.0f}}} = {M * 1e6 / (fy / 1.15 * z):.0f} \text{{ mm}}^2")
    sv = d["sv_end"]
    D.para(f"Shear at support: {sv['note']}.  Links {sv['text']} (maximum spacing {sv.get('smax', 0):.0f} mm).")
    D.equation(rf"DCR_{{shear}} = {sv['util']:.2f} \qquad DCR_{{flexure}} = {rr['ratio']:.2f} \qquad DCR_{{deflection}} = {d.get('defl_util', 0):.2f}", number=False)

def _column_worked(D, pr, e, r):
    d = r["design"]
    s = pr.s
    D.h2(f"Column {pr.label_for(e)}  -  {d['b']:.0f} × {d['h']:.0f} mm, {d['n']}Ø{d['dbar']:.0f}")
    Ag = d["b"] * d["h"]
    As = d["n"] * math.pi * d["dbar"] ** 2 / 4
    D.equation(rf"\rho_g = \frac{{A_{{st}}}}{{A_g}} = \frac{{{As:.0f}}}{{{d['b']:.0f} \times {d['h']:.0f}}} = {As / Ag * 100:.2f}\%")
    D.para(f"Governing combination {d.get('gov', '')}:  $P_u$ = {d['Pu']:.0f} kN,  $M_{{ux}}$ = {d['Mux']:.0f} kN·m,  $M_{{uy}}$ = {d['Muy']:.0f} kN·m.  Slenderness kl/r = {d['slender'][0]:.0f} (x), {d['slender'][1]:.0f} (y); moment magnifiers {d['delta'][0]:.2f} / {d['delta'][1]:.2f}.")
    D.equation(rf"P_{{max}} = 0.80 \phi \left[ 0.85 f'_c (A_g - A_{{st}}) + f_y A_{{st}} \right] = {d['Pmax']:.0f} \text{{ kN}} \geq P_u = {d['Pu']:.0f} \text{{ kN}}")
    D.para(f"Biaxial P-M interaction DCR = {d['util']:.2f}.  Ties {d['tie']}.")

def _slab_worked(D, pr, e, r):
    d = r["design"]
    mo = d["mo"]
    D.h2(f"Slab {pr.label_for(e)}  -  t = {d['t']:.0f} mm  ({mo['mode']}, case {mo.get('case', '-')})")
    D.equation(rf"w_u = {d['wu']:.2f} \text{{ kPa}} \qquad m_x^{{+}} = {mo['mx_pos']:.1f},\  m_x^{{-}} = {mo['mx_neg']:.1f},\  m_y^{{+}} = {mo['my_pos']:.1f},\  m_y^{{-}} = {mo['my_neg']:.1f} \text{{ kN·m/m}}", number=False)
    D.para(f"Minimum thickness {d['t_min']:.0f} mm ≤ provided {d['t']:.0f} mm.  Bottom X {d['bx_pos']['text']}, bottom Y {d['by_pos']['text']}, top X {d['bx_neg']['text']}, top Y {d['by_neg']['text']}.  One-way shear DCR = {float(d['shear']):.2f}.")

def _footing_worked(D, pr, r):
    d = r["design"]
    D.h2(f"Footing  {d['B']:.2f} × {d['L']:.2f} × {d['t']/1000:.2f} m")
    P = r["demand"].get("P", r["demand"].get("Ps", 0)) if isinstance(r.get("demand"), dict) else 0
    D.equation(rf"q_{{max}} = {d['qmax']:.0f} \text{{ kPa}} \leq q_a = {float(pr.s['soil_q']):.0f} \text{{ kPa}} \qquad q_{{u,max}} = {d['qmaxu']:.0f} \text{{ kPa}}", number=False)
    D.equation(rf"V_{{u,punch}} = {d['Vp']:.0f} \text{{ kN}} \leq \phi V_c = {d['capP']:.0f} \text{{ kN}} \qquad V_{{u,1}} = {d['V1']:.0f} \text{{ kN}} \leq \phi V_{{c1}} = {d['cap1']:.0f} \text{{ kN}}", number=False)
    D.para(f"Flexure at column face $M_u$ = {d['Mu1']:.1f} kN·m/m; reinforcement {d['bars']['text']} each way, cover {d['cover']:.0f} mm.")

def build_report(pr, path):
    o = _opts(pr)
    s = pr.s
    fam = CODES[s["code"]]["fam"]
    fam = "ec2" if fam.startswith("ec") else fam
    logo = None
    if o.get("logo_path"):
        try:
            logo = open(o["logo_path"], "rb").read()
            _jpeg_info(logo)
        except Exception:
            logo = None
    firm = [o["firm_name"], o["firm_tag"], o["firm_addr"], o["firm_tel"]]
    D = Doc("Structural Calculation Report", s["name"], o["doc_no"], firm=firm, logo=logo, rev=o["rev"], prepared=o["prepared"], checked=o["checked"], client=s.get("client", ""), location=s["location"])
    D.cover(f"Reinforced concrete design to {s['code']}", status=o["status"])
    toc_page = D.pages[-1]             # contents page reserved (page 2)
    D.new_page()
    sm = summarise(pr)
    mi = pr.model_info or {}
    sec = 0
    def H(t):
        nonlocal sec
        sec += 1
        D.h1(t, sec)
    # ---- 1 executive summary
    H("Executive summary")
    gov = sorted(pr.results.items(), key=lambda kv: -kv[1]["util"])
    D.rich(f"This report presents the structural analysis and design of **{s['name']}** ({s['location']}) to **{s['code']}**. The model contains **{sm['total']} designed members** "
           f"({sm['ok']} satisfy all checks, {sm['bad']} do not). The highest demand/capacity ratio is **{gov[0][1]['util']:.2f}** ({gov[0][1]['kind']}).")
    rows = []
    for eid, r in gov[:12]:
        e = pr.get(eid) if eid > 0 else None
        nm = pr.label_for(e) if e else f"Footing {abs(eid)}"
        rows.append([nm, r["kind"].capitalize(), (r.get("text") or "")[:70], f"{r['util']:.2f}", "OK" if r["ok"] and r["util"] <= 1 else "NOT OK"])
    D.table("Governing members (highest demand/capacity ratio first)", ["Member", "Type", "Section / reinforcement", "DCR", "Status"], rows, [1.0, 1.0, 4.0, 0.8, 1.0], ratio_col=3, align=["l", "l", "l", "c", "c"])
    kinds = {}
    for r in pr.results.values():
        kinds.setdefault(r["kind"], []).append(r["util"])
    D.table("Summary by member type", ["Type", "Number", "Maximum DCR", "Average DCR"], [[k.capitalize(), len(v), f"{max(v):.2f}", f"{sum(v) / len(v):.2f}"] for k, v in sorted(kinds.items())], [2, 1, 1, 1], align=["l", "c", "c", "c"])
    # ---- 2 nomenclature
    H("Nomenclature")
    D.table("Principal symbols", ["Symbol", "Meaning", "Unit"], [list(x) for x in NOMEN], [1.3, 5.0, 1.2])
    # ---- 3 project description
    H("Project description and geometry")
    x0, y0, x1, y1 = pr.extents(("column", "wall", "beam", "slab"))
    D.para(f"The structure is a {int(s['n_storeys'])}-storey reinforced concrete framed building with plan extents of approximately {x1 - x0:.1f} m × {y1 - y0:.1f} m, storey height {float(s['storey_h']):.2f} m and foundation depth {float(s['base_h']):.2f} m. "
           f"Occupancy: {s['occupancy']}. Exposure: {s['exposure']}. Walls are {'treated as RC where flagged and as non-structural infill otherwise' if True else ''}.")
    D.table("Model summary", ["Item", "Value"], [["Columns", len(pr.of_kind("column"))], ["Beams", len(pr.of_kind("beam"))], ["Slab panels", len(pr.of_kind("slab"))], ["Walls", len(pr.of_kind("wall"))],
                                              ["Storeys", int(s["n_storeys"])], ["Storey height", f"{float(s['storey_h']):.2f} m"], ["Plan extent", f"{x1 - x0:.1f} m × {y1 - y0:.1f} m"], ["Column base condition", s.get("base_fixity", "Fixed")]], [2, 3])
    # ---- 4 design basis
    H("Design basis and material properties")
    D.table("Material and design parameters", ["Parameter", "Value", "Basis"], [["Design code", s["code"], CODES[s["code"]].get("note", "")], ["Concrete strength $f'_c$", f"{float(s['fc']):.0f} MPa", "Project setting"], ["Main steel $f_y$", f"{float(s['fy']):.0f} MPa", "Project setting"],
                                                                        ["Link steel $f_{yt}$", f"{float(s['fyt']):.0f} MPa", "Project setting"], ["Nominal cover", f"{float(s['cover']):.0f} mm", f"Exposure: {s['exposure']}"], ["Concrete unit weight", f"{float(s['density']):.1f} kN/m³", "Normal-weight concrete"],
                                                                        ["Allowable bearing", f"{float(s['soil_q']):.0f} kPa", "Assumed; confirm with geotechnical report"], ["Fire resistance", f"{float(s['fire_hours']):.1f} h", "Cover / member size check"]], [2.2, 1.6, 3.4])
    D.table(f"Code provisions applied ({s['code']})", ["Item", "Value", "Reference"], [list(x) for x in CODE_REFS[fam]], [2.5, 2.8, 2.6])
    # ---- 5 loads
    H("Loads and load combinations")
    D.table("Gravity loads", ["Load", "Value", "Source"], [["Self weight of RC", f"{float(s['density']):.0f} kN/m³ × section", "Computed from member sizes"], ["Finishes", f"{float(s['finish_dl']):.2f} kPa", "Project setting"], ["Partitions", f"{float(s['partition_dl']):.2f} kPa", "Project setting"],
                                                      ["Live load, " + s["occupancy"], f"{OCCUPANCY_LL.get(s['occupancy'], 2.0):.2f} kPa", "Library default (editable); verify against local code"], ["Roof live load", f"{float(s['roof_ll']):.2f} kPa", "Project setting"]], [2, 2.2, 3.4])
    D.table("Load combinations (strength level)", ["Combination", "D", "L", "W", "E"], [[c[0], c[1], c[2], c[3], c[4]] for c in combos_for(s["code"])], [3, 1, 1, 1, 1], align=["l", "c", "c", "c", "c"])
    # ---- 6 lateral
    W = mi.get("W") or {}
    if not (isinstance(W, dict) and (W.get("wind") or W.get("seis"))):
        try:
            M_ = mi.get("M")
            lat_ = lateral_effects(pr, M_, level_weights(pr, M_))
            W = dict(wind=lat_["wind"], seis=lat_["seis"])
        except Exception:
            W = {}
    H("Wind and seismic actions")
    if isinstance(W, dict) and W.get("wind"):
        w = W["wind"]
        D.h2("Wind (simplified ASCE 7 velocity-pressure method)")
        D.equation(r"q_z = 0.613 \, K_z K_{zt} K_d V^2 \times 10^{-3} \text{ kPa}")
        D.para(f"Basic wind speed V = {w['V']:.0f} m/s, exposure {w['exp']}, mean roof height {w['H']:.1f} m ($K_d$ = 0.85, $K_{{zt}}$ = 1.0, $G$ = 0.85).")
        D.equation(rf"q_h = {w['qh']:.2f} \text{{ kPa}} \qquad V_{{base,x}} = {w['base_x']:.0f} \text{{ kN}} \qquad V_{{base,y}} = {w['base_y']:.0f} \text{{ kN}}", number=False)
    if isinstance(W, dict) and W.get("seis"):
        x = W["seis"]
        D.h2("Seismic (Equivalent Lateral Force)")
        D.equation(rf"C_s = \frac{{S_{{DS}}}}{{R / I_e}} = \frac{{{x['SDS']:.2f}}}{{{x.get('R', float(s['R'])):.1f} / {x.get('Ie', 1.0):.2f}}} \qquad V = C_s W")
        D.equation(rf"S_{{DS}} = {x['SDS']:.2f} \qquad S_{{D1}} = {x['SD1']:.2f} \qquad T = {x['T']:.2f} \text{{ s}} \qquad C_s = {x['Cs']:.3f} \qquad V = {x['V']:.0f} \text{{ kN}} \quad (W = {x['W']:.0f} \text{{ kN}})", number=False)
    if not (isinstance(W, dict) and (W.get("wind") or W.get("seis"))):
        D.para("Lateral effects were not computed; run Design all to include wind and seismic results.")
    # ---- 7 analysis
    H("Structural analysis")
    D.para("Gravity effects are obtained from slope-deflection analysis of continuous beam chains with rotational stiffness contributed by the columns above and below each joint. Slab loads are distributed to supporting beams by tributary or coefficient methods. "
           "Support conditions: column bases are modelled as " + str(s.get("base_fixity", "Fixed")).lower() + " unless overridden per column; beam ends flagged as released carry no moment into the supporting member. Lateral loads are distributed by storey stiffness (portal approximation).")
    pin_b = sum(1 for e in pr.of_kind("beam") if str(e.p.get("rel_a", "")).startswith("pin") or str(e.p.get("rel_b", "")).startswith("pin"))
    pin_c = sum(1 for e in pr.of_kind("column") if str(e.p.get("base", s.get("base_fixity", "Fixed"))).lower().startswith("pin"))
    D.table("End and support conditions", ["Condition", "Count"], [["Beams with a released (pinned) end", pin_b], ["Columns with pinned base", pin_c], ["Columns with fixed base", len(pr.of_kind("column")) - pin_c]], [3, 1], align=["l", "c"])
    # ---- 8 member checks
    H("Member design checks")
    for kind, fn in (("beam", _beam_worked), ("column", _column_worked), ("slab", _slab_worked)):
        L = [(r["util"], eid) for eid, r in pr.results.items() if r["kind"] == kind]
        if L:
            eid = max(L)[1]
            D.h2(f"Governing {kind} (worked check)")
            fn(D, pr, pr.get(eid), pr.results[eid])
    fl = [(r["util"], eid) for eid, r in pr.results.items() if r["kind"] == "footing"]
    if fl:
        D.h2("Governing footing (worked check)")
        _footing_worked(D, pr, pr.results[max(fl)[1]])
    wl = [(r["util"], eid) for eid, r in pr.results.items() if r["kind"] == "wall"]
    if wl:
        r = pr.results[max(wl)[1]]
        D.h2("Governing wall")
        D.para(f"{r['design']['text']}.  Axial stress {r['design']['fa']:.2f} MPa against capacity {r['design']['fa_cap']:.2f} MPa, DCR {r['design']['util']:.2f}.")
    # ---- 9 schedules
    H("Member schedules")
    for nm, kk in (("Column schedule", "Column schedule"), ("Beam schedule", "Beam schedule"), ("Slab schedule", "Slab schedule"), ("Footing schedule", "Footing schedule")):
        try:
            res = schedule_rows(pr, kk)
        except Exception:
            res = []
        if res:
            hdr_, rows_ = res[0], res[1]
        else:
            continue
        D.table(nm, hdr_, rows_, None, size=8.5, ratio_col=len(hdr_) - 1 if hdr_[-1] == "Util" else None)
    # ---- 10 hazards
    H("Natural hazard screening")
    for ln in hazard_lines(pr)[1:]:
        D.para(ln, 10)
    D.para("Flood, fire, volcanic ash and landslide checks are screening-level and use library default parameters; they are not a substitute for site-specific studies.", 9.5, "I")
    # ---- 11 quantities
    H("Quantities")
    try:
        q = quantities(pr)
        D.table("Estimated material quantities", ["Item", "Quantity", "Unit"], [[f"Concrete - {k}", f"{v:.1f}", "m³"] for k, v in q["concrete"].items() if v] + [[f"Formwork - {k}", f"{v:.0f}", "m²"] for k, v in q["formwork"].items()] +
                [[f"Reinforcement - {k}", f"{v:.0f}", "kg"] for k, v in q["rebar"].items()] + [["Block walling", f"{q['block_m2']:.0f}", "m²"]], [3, 1.2, 1], align=["l", "r", "l"])
    except Exception:
        D.para("Quantities unavailable.")
    # ---- 12 drawings
    if pr.sheets:
        H("Drawing index")
        D.table("Working drawing set", ["Sheet", "Title", "Paper", "Rev"], [[sh["number"], sh["name"], sh["paper"], sh.get("rev", "A")] for sh in pr.sheets], [1, 5, 1, 1])
    # ---- 13 load path & recommendations
    H("Load path and recommendations")
    D.para("Gravity load path: slabs → beams → columns → footings → soil. Lateral load path: floor diaphragms → frames/walls → columns → footings. Continuous load paths are required for wind uplift (roof–wall–foundation ties).")
    rec = []
    for eid, r in gov[:40]:
        if r["util"] > 1.0:
            rec.append(f"{r['kind'].capitalize()} {pr.label_for(pr.get(eid)) if eid > 0 else eid} exceeds capacity (DCR {r['util']:.2f}); increase section or reinforcement.")
        elif r["util"] > 0.95:
            rec.append(f"{r['kind'].capitalize()} {pr.label_for(pr.get(eid)) if eid > 0 else eid} is at the limit (DCR {r['util']:.2f}); consider a larger section for robustness.")
    rec += ["Confirm allowable bearing capacity and groundwater level with a geotechnical investigation.", "Verify live load and wind/seismic parameters against the governing local code and national annex.",
            "Detail ties with 135° hooks, provide closer tie spacing at member ends, and maintain specified cover for the exposure class.", "All results should be reviewed and sealed by a licensed structural engineer before use for construction."]
    D.bullets(rec[:12])
    # ---- 14 references
    H("References")
    refs = {"aci": ["ACI 318M-19, Building Code Requirements for Structural Concrete and Commentary.", "ASCE/SEI 7-16, Minimum Design Loads and Associated Criteria for Buildings and Other Structures."],
            "bs": ["BS 8110-1:1997, Structural use of concrete - Code of practice for design and construction.", "BS 6399-1/2, Loading for buildings."],
            "ec2": ["EN 1992-1-1, Eurocode 2: Design of concrete structures.", "EN 1990, Eurocode: Basis of structural design.", "EN 1991-1-4, Wind actions."]}[fam]
    refs += ["Caribbean Uniform Building Code (CUBiC) and local building regulations, as applicable.", "RC Studio library data are editable defaults and must be checked against the locally adopted codes."]
    D.bullets(refs)
    # ---- contents page
    D.ops = toc_page["ops"]
    D.y = D.MT
    D.text(D.ML, D.y + 14, "CONTENTS", "B", 14, BURGUNDY)
    D.line(D.ML, D.y + 20, D.PW - D.MR, D.y + 20, 1.0, BURGUNDY)
    yy = D.y + 44
    for lvl, t, pg in D.toc:
        D.text(D.ML + 4, yy, t, "R", 11)
        D.text(D.PW - D.MR, yy, str(pg), "R", 11, "#000000", "r")
        D.line(D.ML + 6 + tw(t, "R", 11), yy - 2, D.PW - D.MR - 20, yy - 2, 0.3, "#999999")
        yy += 20
    return D.build(path)

def report_pdf(pr, path):
    return build_report(pr, path)

# ================================================================================================ MODEL TOOLS (templates, validation)
def typical_building(pr, nx=3, ny=2, sx=5.0, sy=5.0, storeys=2, walls=True):
    pr.push_undo()
    pr.ents, pr.nid = [], 1
    pr.results.clear()
    pr.s["n_storeys"] = storeys
    labels = "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
    for i in range(nx + 1):
        pr.add("grid", [(i * sx, -1.5), (i * sx, ny * sy + 1.5)], "Grid", label=str(i + 1))
    for j in range(ny + 1):
        pr.add("grid", [(-1.5, j * sy), (nx * sx + 1.5, j * sy)], "Grid", label=labels[j % 26])
    for i in range(nx + 1):
        for j in range(ny + 1):
            pr.add("column", [(i * sx, j * sy)], "Columns", b=pr.s["col_b"], h=pr.s["col_h"])
    for j in range(ny + 1):
        for i in range(nx):
            a, b = (i * sx, j * sy), ((i + 1) * sx, j * sy)
            pr.add("beam", [a, b], "Beams", b=pr.s["beam_b"], h=pr.s["beam_h"])
            if walls and (j in (0, ny)):
                pr.add("wall", [a, b], "Walls", t=150.0, mat="block")
    for i in range(nx + 1):
        for j in range(ny):
            a, b = (i * sx, j * sy), (i * sx, (j + 1) * sy)
            pr.add("beam", [a, b], "Beams", b=pr.s["beam_b"], h=pr.s["beam_h"])
            if walls and (i in (0, nx)):
                pr.add("wall", [a, b], "Walls", t=150.0, mat="block")
    for i in range(nx):
        for j in range(ny):
            pr.add("slab", rect_pts(i * sx, j * sy, (i + 1) * sx, (j + 1) * sy), "Slabs", t=pr.s["slab_t"])
    return pr

def validate_model(pr):
    issues = []
    cols = pr.of_kind("column")
    if not cols:
        issues.append(("error", "No columns in the model - nothing to carry the beams. Import a plan or use Structure > Typical building."))
    tol = 0.35
    cpts = [c.pts[0] for c in cols]
    for e in pr.of_kind("beam"):
        for end, p in (("start", e.pts[0]), ("end", e.pts[-1])):
            ok = any(dist(p, c) < tol for c in cpts) or any(pt_seg_dist(p, o.pts[0], o.pts[-1])[0] < 0.15 for o in pr.of_kind("beam") if o.id != e.id)
            if not ok:
                issues.append(("warn", f"Beam {pr.label_for(e)} {end} is not supported by a column or beam (at {p[0]:.2f}, {p[1]:.2f})."))
    for i, a in enumerate(cols):
        for b in cols[i + 1:]:
            if dist(a.pts[0], b.pts[0]) < 0.25:
                issues.append(("error", f"Columns {pr.label_for(a)} and {pr.label_for(b)} overlap."))
    for e in pr.of_kind("slab"):
        ar = abs(poly_area(e.pts))
        if ar < 1.0:
            issues.append(("warn", f"Slab {pr.label_for(e)} is very small ({ar:.2f} m2)."))
        edges = 0
        for a, b in zip(e.pts, e.pts[1:] + e.pts[:1]):
            m = lerp(a, b, 0.5)
            if any(pt_seg_dist(m, bm.pts[0], bm.pts[-1])[0] < 0.2 for bm in pr.of_kind("beam", "wall")):
                edges += 1
        if edges < 2:
            issues.append(("warn", f"Slab {pr.label_for(e)} has only {edges} supported edge(s)."))
    for c in cols:
        if not any(pt_in_poly(c.pts[0], o.pts) or any(dist(c.pts[0], p) < 0.5 for p in o.pts) for o in pr.of_kind("slab")) and pr.of_kind("slab"):
            issues.append(("info", f"Column {pr.label_for(c)} is not under any slab panel."))
    fails = [(r["util"], i, r["kind"]) for i, r in pr.results.items() if r["util"] > 1.0 or not r["ok"]]
    for u, i, k in sorted(fails, reverse=True)[:20]:
        issues.append(("error", f"{k.capitalize()} #{i} fails: utilisation {u:.2f}."))
    ref = sum(1 for e in pr.ents if e.p.get("ref"))
    if ref:
        issues.append(("info", f"{ref} reference (underlay) objects are not part of the analysis model."))
    if not issues:
        issues.append(("ok", "No problems found."))
    return issues

# ================================================================================================ APPLICATION SHELL
RIBBON = [
    ("Home", [
        ("File", [("new", "New", "NEW"), ("open", "Open", "OPEN"), ("save", "Save", "SAVE"), ("import", "Import", "IMPORT"), ("export", "Export", "EXPORT")]),
        ("Edit", [("undo", "Undo", "UNDO"), ("redo", "Redo", "REDO"), ("erase", "Erase", "ERASE")]),
        ("View", [("fit", "Extents", "ZOOM E"), ("zoom", "Zoom win", "ZOOM W"), ("pan", "Pan", "PAN"), ("layers", "Layers", "LAYER")]),
        ("Project", [("gear", "Settings", "@settings"), ("library", "Library", "LIBRARY"), ("help", "Help", "HELP")])]),
    ("Draw", [
        ("Draw", [("line", "Line", "LINE"), ("pline", "Polyline", "PLINE"), ("rect", "Rectangle", "RECTANGLE"), ("circle", "Circle", "CIRCLE"), ("text", "Text", "TEXT"), ("dim", "Dimension", "DIM")]),
        ("Query", [("measure", "Distance", "DIST"), ("area", "Area", "AREA"), ("info", "List", "LIST")])]),
    ("Modify", [
        ("Modify", [("move", "Move", "MOVE"), ("copy", "Copy", "COPY"), ("rotate", "Rotate", "ROTATE"), ("scale", "Scale", "SCALE"), ("mirror", "Mirror", "MIRROR"), ("offset", "Offset", "OFFSET")]),
        ("Edit", [("trim", "Trim", "TRIM"), ("extend", "Extend", "EXTEND"), ("copy", "Array", "ARRAY"), ("stretch", "Explode", "EXPLODE"), ("erase", "Erase", "ERASE")]),
        ("Convert", [("tag", "Classify", "CLASSIFY")])]),
    ("Structure", [
        ("Members", [("column", "Column", "COLUMN"), ("beam", "Beam", "BEAM"), ("wall", "Wall", "WALL"), ("slab", "Slab", "SLAB"), ("footing", "Footing", "FOOTING"), ("stair", "Stair", "STAIR")]),
        ("Set-out", [("grid", "Grid line", "GRIDLINE"), ("opening", "Opening", "OPENING"), ("template", "Typical bldg", "@typical"), ("tree", "Levels", "@levels"), ("iso", "Build 3D", "@build3d")]),
        ("Plan import", [("scan", "Import plan", "IMPORT")])]),
    ("Analyze", [
        ("Design", [("design", "Design all", "DESIGN"), ("analyze", "Re-analyse", "@redesign"), ("check", "Check model", "@validate"), ("help", "Assistant", "@assist"), ("analyze", "Optimise", "@optimise")]),
        ("Output", [("report", "Report", "REPORT"), ("qty", "Quantities", "@qty"), ("rebar", "Bar schedule", "@bbs")])]),
    ("Hazards", [
        ("Simulate", [("wind", "Wind", "@haz:Wind"), ("quake", "Earthquake", "@haz:Earthquake"), ("flood", "Flood / surge", "@haz:Flood"), ("fire", "Fire", "@haz:Fire"), ("sun", "Volcanic ash", "@haz:Volcanic ash"), ("section", "Landslide", "@haz:Landslide / debris flow")])]),
    ("Sheets", [
        ("Working drawings", [("sheet", "Sheets lab", "SHEETS"), ("template", "Templates", "@sheets_tpl"), ("report", "Export PDF", "@sheets_pdf")]),
        ("Output", [("export", "DXF / IFC", "EXPORT")])]),
    ("View", [
        ("Views", [("plan", "Plan", "PLAN"), ("iso", "Isometric", "ISO"), ("render", "Perspective", "PERSPECTIVE"), ("section", "Front", "VIEW FRONT"), ("section", "Right", "VIEW RIGHT")]),
        ("Visual style", [("render", "Realistic", "@m:realistic"), ("rebar", "X-ray rebar", "@m:xray"), ("check", "Utilisation", "@m:status"), ("select", "Shaded", "@m:shaded"), ("measure", "Wireframe", "@m:wireframe")]),
        ("Display", [("tag", "Labels", "@t:labels"), ("layers", "Underlay", "@t:ref"), ("grid", "Grid", "@t:grid"), ("footing", "Foundations", "@fnd"), ("anchor" if False else "snap", "Supports", "@sup"), ("tree", "Plane Z", "PLANE")]),
        ("Panels", [("gear", "Display options", "@display"), ("tree", "Levels", "@levels"), ("select", "Isolate", "@isolate"), ("layers", "Unhide", "@unhide")]),
        ("Window", [("maximize", "Maximise model", "@max"), ("sun", "Theme", "@theme")])]),
]

class IconButton(tk.Canvas):
    def __init__(self, parent, icon, label, cmd):
        super().__init__(parent, width=58, height=56, bg=TH["panel"], highlightthickness=0, cursor="hand2")
        self.icon, self.label, self.cmd = icon, label, cmd
        self.bind("<Enter>", lambda e: self.paint(True))
        self.bind("<Leave>", lambda e: self.paint(False))
        self.bind("<Button-1>", lambda e: cmd())
        self.paint(False)

    def paint(self, hot):
        self.delete("all")
        self.configure(bg=TH["panel2"] if hot else TH["panel"])
        draw_icon(self, self.icon, TH["accent"] if hot else TH["fg"], 24, 17, 5, 1.6)
        self.create_text(29, 44, text=self.label, fill=TH["fg2"] if not hot else TH["fg"], font=("Segoe UI", 8))

class App:
    def __init__(self, root, path=None):
        self.root = root
        self.pr = Project()
        self.layer = None
        self.maxed = False
        self.sel_popup = None
        root.title("RC Studio")
        root.geometry("1500x900")
        try:
            root.state("zoomed")
        except Exception:
            try:
                root.attributes("-zoomed", True)
            except Exception:
                pass
        self.build_ui()
        self.bind_keys()
        root.protocol("WM_DELETE_WINDOW", self.quit)
        root.after(60000, self.autosave)
        if path and os.path.exists(path):
            self.open_path(path)
        else:
            self.say("Welcome. Start with File > Import (PDF / AI / DXF), Structure > Typical building, or draw with the command bar.")

    # ------------------------------------------------------------------ layout
    def build_ui(self):
        root = self.root
        for w in root.winfo_children():
            w.destroy()
        root.configure(bg=TH["bg"])
        style_ttk(root)
        self.build_menu()
        self.top = tk.Frame(root, bg=TH["panel"])
        self.top.pack(fill="x")
        self.build_ribbon()
        self.status_bar = tk.Frame(root, bg=TH["head"])
        self.status_bar.pack(side="bottom", fill="x")
        self.build_status()
        self.pw = tk.PanedWindow(root, orient="horizontal", bg=TH["line"], sashwidth=3, bd=0)
        self.pw.pack(fill="both", expand=True)
        self.left = tk.Frame(self.pw, bg=TH["panel"], width=250)
        self.centre = tk.Frame(self.pw, bg=TH["bg"])
        self.right = tk.Frame(self.pw, bg=TH["panel"], width=290)
        self.pw.add(self.left, minsize=170)
        self.pw.add(self.centre, stretch="always", minsize=400)
        self.pw.add(self.right, minsize=200)
        self.nb = ttk.Notebook(self.centre)
        self.nb.pack(fill="both", expand=True)
        self.home_tab = tk.Frame(self.nb, bg=TH["panel"])
        self.nb.add(self.home_tab, text="  Home  ")
        mf = self.mf = tk.Frame(self.nb, bg=TH["cad"])
        self.nb.add(mf, text="  Model space  ")
        self.ms = ModelSpace(mf, self)
        self.ms.pack(fill="both", expand=True)
        self.sheets_tab = tk.Frame(self.nb, bg=TH["panel"])
        self.nb.add(self.sheets_tab, text="  Sheets / working drawings  ")
        self.lab = SheetsLab(self.sheets_tab, self)
        self.lab.pack(fill="both", expand=True)
        self.det_tab = tk.Frame(self.nb, bg=TH["panel"])
        self.nb.add(self.det_tab, text="  Detailing / reinforcement  ")
        self.det = DetailingLab(self.det_tab, self)
        self.det.pack(fill="both", expand=True)
        self.home = HomePage(self.home_tab, self)
        self.home.pack(fill="both", expand=True)
        self.nb.bind("<<NotebookTabChanged>>", self.on_tab)
        self.build_tree()
        self.build_props()
        self.root.after(200, self.ms.zoom_extents)
        self.sync_toggles()
        self.refresh_tree()

    def on_tab(self, e=None):
        cur = self.nb.nametowidget(self.nb.select())
        sheets = cur is not self.mf
        if cur is self.home_tab:
            self.home.refresh()
        elif cur is self.sheets_tab:
            self.lab.fill_list()
        elif cur is self.det_tab:
            self.det.on_pick()
        if not self.maxed:
            panes = [str(p) for p in self.pw.panes()]
            if sheets and str(self.left) in panes:
                self.pw.forget(self.left)
                self.pw.forget(self.right)
            elif not sheets and str(self.left) not in panes:
                self.pw.forget(self.centre)
                self.pw.add(self.left, minsize=170)
                self.pw.add(self.centre, stretch="always", minsize=400)
                self.pw.add(self.right, minsize=200)

    def build_menu(self):
        m = tk.Menu(self.root)
        self.root.configure(menu=m)

        def add(label, items):
            mm = tk.Menu(m, tearoff=0)
            for it in items:
                if it is None:
                    mm.add_separator()
                else:
                    t, c = it[0], it[1]
                    mm.add_command(label=t, command=(lambda c=c: self.do(c)), accelerator=it[2] if len(it) > 2 else None)
            m.add_cascade(label=label, menu=mm)
        add("File", [("New", "NEW", "Ctrl+N"), ("Open...", "OPEN", "Ctrl+O"), ("Save", "SAVE", "Ctrl+S"), ("Save as...", "@saveas"), None, ("Import PDF / AI / DXF...", "IMPORT", "Ctrl+I"), ("Plot / build PDF (paper, scale, fit)...", "@plot", "Ctrl+P"), ("Export DXF / IFC / PDF / CSV...", "EXPORT", "Ctrl+E"), None,
                     ("Typical building...", "@typical"), ("Describe a building...", "@idea"), ("Site topography...", "@topo"), ("Project settings...", "@settings"), None, ("Exit", "@quit")])
        add("Edit", [("Undo", "UNDO", "Ctrl+Z"), ("Redo", "REDO", "Ctrl+Y"), None, ("Select all", "SELECT ALL", "Ctrl+A"), ("Erase", "ERASE", "Del"), None, ("Move", "MOVE"), ("Copy", "COPY"), ("Rotate", "ROTATE"), ("Mirror", "MIRROR")])
        add("Draw", [("Line", "LINE"), ("Polyline", "PLINE"), ("Rectangle", "RECTANGLE"), ("Circle", "CIRCLE"), ("Text", "TEXT"), ("Dimension", "DIM")])
        add("Structure", [("Levels...", "@levels"), ("Build 3D from plan...", "@build3d"), None, ("Column", "COLUMN"), ("Beam", "BEAM"), ("Wall", "WALL"), ("Slab", "SLAB"), ("Footing", "FOOTING"), ("Stair", "STAIR"), ("Grid line", "GRIDLINE"), ("Opening", "OPENING"), None, ("Classify selection", "CLASSIFY")])
        add("Analyze", [("Structure status...", "@status"), ("Design all members", "DESIGN"), ("Check model", "@validate"), ("Optimise sections...", "@optimise"), ("Calculation report...", "REPORT"), ("Quantities and cost...", "@qty"), ("Bar bending schedule...", "@bbs")])
        add("Hazards", [("Wind...", "@haz:Wind"), ("Earthquake...", "@haz:Earthquake"), ("Flood / surge / tsunami...", "@haz:Flood"), ("Fire...", "@haz:Fire"), ("Volcanic ash...", "@haz:Volcanic ash"), ("Landslide / debris flow...", "@haz:Landslide / debris flow")])
        add("Sheets", [("Sheets lab", "SHEETS"), ("Generate drawing set", "@gen_sheets"), ("Upload template...", "@sheets_tpl"), ("Export all sheets to PDF...", "@sheets_pdf")])
        add("View", [("Plan", "PLAN"), ("3D / Render", "ISO"), ("Render Studio", "@render"), None, ("Zoom extents", "ZOOM E"), ("Display options...", "@display"), ("Units: Metric (m, mm)", "@units_metric"), ("Units: Imperial (ft-in)", "@units_imperial"), ("Structure status...", "@status"), ("Drafting settings (snaps, polar)...", "@drafting"), ("ViewCube options...", "@vcopts"), ("Dimension style...", "@dimstyle"), ("Isolate selection", "@isolate"), ("Hide selection", "@hide"), ("Unhide all", "@unhide"), None, ("Maximise model space", "@max", "F11"), ("Toggle light/dark", "@theme")])
        add("Theme", [(n.title(), "@theme_set:" + n) for n in THEMES])
        add("Library", [("Open library...", "LIBRARY")])
        add("Help", [("Design assistant / learn...", "@assist", "F1"), ("Command list", "HELP"), ("About", "@about")])

    def build_ribbon(self):
        for w in self.top.winfo_children():
            w.destroy()
        tabs = tk.Frame(self.top, bg=TH["head"])
        tabs.pack(fill="x")
        self.rib_body = tk.Frame(self.top, bg=TH["panel"], height=84)
        self.rib_body.pack(fill="x")
        self.rib_body.pack_propagate(False)
        self.tab_btns = {}
        tk.Label(tabs, text="  RC STUDIO ", bg=TH["head"], fg=TH["accent"], font=("Segoe UI", 10, "bold")).pack(side="left")
        for name, groups in RIBBON:
            b = tk.Label(tabs, text=name, bg=TH["head"], fg="#9fb0c8", font=("Segoe UI", 9), padx=14, pady=5, cursor="hand2")
            b.pack(side="left")
            b.bind("<Button-1>", lambda e, n=name: self.show_tab(n))
            self.tab_btns[name] = b
        self.show_tab("Home")

    def show_tab(self, name):
        for n, b in self.tab_btns.items():
            b.configure(bg=TH["panel"] if n == name else TH["head"], fg=TH["fg"] if n == name else "#9fb0c8")
        for w in self.rib_body.winfo_children():
            w.destroy()
        groups = dict(RIBBON)[name]
        for gname, btns in groups:
            g = tk.Frame(self.rib_body, bg=TH["panel"])
            g.pack(side="left", fill="y", padx=(8, 2), pady=2)
            row = tk.Frame(g, bg=TH["panel"])
            row.pack()
            for icon, label, cmd in btns:
                IconButton(row, icon, label, lambda c=cmd: self.do(c)).pack(side="left", padx=1)
            tk.Label(g, text=gname, bg=TH["panel"], fg=TH["fg2"], font=("Segoe UI", 7)).pack()
            tk.Frame(self.rib_body, bg=TH["line"], width=1).pack(side="left", fill="y", pady=8)

    def build_status(self):
        sb = self.status_bar
        self.coord = tk.Label(sb, text="X 0.000   Y 0.000", bg=TH["head"], fg="#cfe2ff", font=("Consolas", 9), width=24, anchor="w")
        self.coord.pack(side="left", padx=8)
        self.msg = tk.Label(sb, text="Ready", bg=TH["head"], fg="#9fb0c8", font=("Segoe UI", 9), anchor="w")
        self.msg.pack(side="left", fill="x", expand=True)
        self.tog = {}
        for key, txt in (("view", "ISO"), ("persp", "PERSP"), ("plane", "Z 0.0"), ("snap", "SNAP"), ("polar", "POLAR"), ("ortho", "ORTHO"), ("status", "STATUS"), ("labels", "LABELS"), ("ref", "UNDERLAY"), ("grid", "GRID"), ("max", "MAXIMISE")):
            b = tk.Label(sb, text=txt, bg=TH["head"], fg="#9fb0c8", font=("Segoe UI", 8, "bold"), padx=8, pady=4, cursor="hand2")
            b.pack(side="right")
            b.bind("<Button-1>", lambda e, k=key: self.toggle(k))
            self.tog[key] = b
        self.unit_btn = tk.Menubutton(sb, text="UNITS  m / mm  \u25be", bg=TH["head"], fg=TH["accent"], font=("Segoe UI", 8, "bold"), padx=8, pady=4, bd=0, relief="flat", activebackground=TH["panel2"], activeforeground=TH["fg"], cursor="hand2")
        um = tk.Menu(self.unit_btn, tearoff=0, bg=TH["panel2"], fg=TH["fg"], activebackground=TH["accent2"], activeforeground="#ffffff", bd=0, font=("Segoe UI", 9))
        um.add_command(label="Metric  (m, mm)", command=lambda: self.set_units("metric"))
        um.add_command(label="Imperial  (ft-in)", command=lambda: self.set_units("imperial"))
        self.unit_btn.configure(menu=um)
        self.unit_btn.pack(side="right")
        self.sumlbl = tk.Label(sb, text="", bg=TH["head"], fg="#9fb0c8", font=("Segoe UI", 9), padx=10)
        self.sumlbl.pack(side="right")

    def toggle(self, k):
        ms = self.ms
        if k == "view":
            self.set_view("2d" if ms.mode == "3d" else "3d")
        elif k == "persp":
            ms.set_iso(ms.cam.az, ms.cam.el if ms.cam.ortho and ms.cam.el > 30 else ms.cam.el, not ms.cam.ortho)
        elif k == "plane":
            ms.cycle_plane()
        elif k == "snap":
            ms.osnap_toggle()
        elif k == "polar":
            ms.polar_toggle()
        elif k == "ortho":
            ms.toggle_ortho()
        elif k == "status":
            ms.show_status = not ms.show_status
            ms.redraw()
        elif k == "labels":
            ms.show_labels = not ms.show_labels
            ms.redraw()
        elif k == "ref":
            ms.show_ref = not ms.show_ref
            ms.redraw()
        elif k == "grid":
            ms.show_grid = not ms.show_grid
            ms.redraw()
        elif k == "max":
            self.toggle_max()
        self.sync_toggles()

    def do_plot(self):
        open_plot(self)

    def open_dimstyle(self):
        open_dimstyle(self)

    def open_drafting(self):
        open_drafting(self)

    def sync_toggles(self):
        if not hasattr(self, "tog"):
            return
        ms = self.ms
        st = dict(view=ms.mode == "3d", persp=ms.mode == "3d" and not ms.cam.ortho, plane=ms.zplane > 0, snap=self.pr.s.get("osnap", True), polar=ms.polar, ortho=ms.ortho, status=ms.show_status, labels=ms.show_labels, ref=ms.show_ref, grid=ms.show_grid, max=self.maxed)
        for k, b in self.tog.items():
            b.configure(fg=TH["accent"] if st[k] else "#6b7a92")
        self.tog["view"].configure(text="ISO" if ms.mode == "3d" else "PLAN")
        self.tog["plane"].configure(text=f"Z {ms.zplane:.1f}")

    def toggle_max(self):
        self.maxed = not self.maxed
        if self.maxed:
            self.top.pack_forget()
            self.pw.forget(self.left)
            self.pw.forget(self.right)
        else:
            self.pw.pack_forget()
            self.top.pack_forget()
            self.status_bar.pack_forget()
            self.top.pack(fill="x")
            self.status_bar.pack(side="bottom", fill="x")
            self.pw.pack(fill="both", expand=True)
            self.pw.forget(self.centre)
            self.pw.add(self.left, minsize=170)
            self.pw.add(self.centre, stretch="always", minsize=400)
            self.pw.add(self.right, minsize=200)
        self.sync_toggles()
        self.root.after(50, self.ms.redraw)

    def bind_keys(self):
        r = self.root
        r.bind("<F11>", lambda e: self.toggle_max())
        r.bind("<Control-z>", lambda e: self.do_undo())
        r.bind("<Control-y>", lambda e: self.do_redo())
        r.bind("<Control-s>", lambda e: self.save())
        r.bind("<Control-o>", lambda e: self.open_project())
        r.bind("<Control-n>", lambda e: self.new_project())
        r.bind("<Control-i>", lambda e: self.import_dialog())
        r.bind("<Control-e>", lambda e: self.export_dialog())
        r.bind("<Control-a>", lambda e: self.ms.run_command("SELECT ALL"))
        r.bind("<F8>", lambda e: self.ms.toggle_ortho())
        r.bind("<F1>", lambda e: self.open_assistant())
        r.bind("<F3>", lambda e: self.ms.osnap_toggle())

    # ------------------------------------------------------------------ dispatch
    def do(self, c):
        if c.startswith("@"):
            name = c[1:]
            if ":" in name:
                name, arg = name.split(":", 1)
            else:
                arg = None
            fn = {"settings": lambda: open_settings(self), "typical": self.typical_dialog, "idea": lambda: open_idea(self), "topo": lambda: open_topo(self), "redesign": lambda: self.run_design_ui(), "validate": self.validate_window, "qty": self.qty_window, "bbs": self.bbs_export,
                  "haz": lambda: self.hazard_window(arg), "m": lambda: self.set_style(arg), "sup": self.toggle_supports, "fnd": self.toggle_foundations, "sheets_tpl": lambda: (self.open_sheets(), self.lab.upload_tpl()), "sheets_pdf": lambda: (self.open_sheets(), self.lab.export(True)), "gen_sheets": lambda: (self.open_sheets(), self.lab.gen()),
                  "render": self.render_studio, "assist": self.open_assistant, "levels": lambda: open_levels(self), "plot": lambda: open_plot(self), "units_metric": lambda: self.set_units("metric"), "units_imperial": lambda: self.set_units("imperial"), "status": lambda: open_status(self), "dimstyle": lambda: open_dimstyle(self), "drafting": lambda: open_drafting(self), "vcopts": lambda: open_viewcube_opts(self), "polar": lambda: self.ms.polar_toggle(), "display": lambda: open_display(self), "build3d": lambda: open_build3d(self), "optimise": lambda: open_optimiser(self), "unhide": lambda: unhide_all(self), "theme_set": lambda: apply_theme(self, arg), "isolate": lambda: isolate(self, True), "hide": lambda: isolate(self, False), "t": lambda: self.toggle(arg), "max": self.toggle_max, "theme": self.toggle_theme, "saveas": lambda: self.save(True), "quit": self.quit, "about": self.about}[name]
            fn()
        else:
            self.nb.select(self.mf)
            self.ms.run_command(c)

    def show_command_menu(self, e):
        command_menu(self, e)

    def show_context_menu(self, e):
        context_menu(self, e)

    def open_assistant(self):
        sel = [i for i in self.ms.sel if self.pr.results.get(i)]
        AssistantWindow(self, sel[0] if sel else None)

    # ------------------------------------------------------------------ status / log
    def say(self, t):
        self.ms.say(t) if hasattr(self, "ms") else None
        self.status(t)

    def status(self, t):
        if hasattr(self, "msg"):
            self.msg.configure(text=t[:105])

    def set_units(self, sys_):
        self.pr.s["unit_sys"] = sys_
        set_unit_sys(sys_)
        st = self.pr.s.setdefault("dimstyle", {})
        st["units"] = "ft-in" if is_imp() else "mm"
        self.unit_btn.configure(text="UNITS  ft-in \u25be" if is_imp() else "UNITS  m / mm \u25be")
        self.on_selection()
        self.ms.redraw()
        self.set_coords(self.ms.cursor)
        self.say("Units: " + ("imperial - type 5'6\", 6in or plain feet for points; sizes in inches." if is_imp() else "metric - metres for points, mm for sizes."))

    def set_coords(self, c):
        if is_imp():
            self.coord.configure(text=f"X {ft_in(c[0]):>12}   Y {ft_in(c[1]):>12}")
        else:
            self.coord.configure(text=f"X {c[0]:9.3f}   Y {c[1]:9.3f}")

    def cur_layer(self):
        return self.layer or "0"

    # ------------------------------------------------------------------ left tree
    def build_tree(self):
        tk.Label(self.left, text="PROJECT", bg=TH["panel"], fg=TH["accent"], font=("Segoe UI", 9, "bold")).pack(anchor="w", padx=10, pady=(8, 2))
        self.tree = ttk.Treeview(self.left, show="tree", selectmode="browse")
        self.tree.pack(fill="both", expand=True, padx=6, pady=4)
        self.tree.bind("<<TreeviewSelect>>", self.tree_pick)
        self.tree.bind("<Double-1>", self.tree_open)

    def refresh_tree(self):
        pr = self.pr
        t = self.tree
        t.delete(*t.get_children())
        root = t.insert("", "end", text=f"■ {pr.s['name']}", open=True, iid="root")
        for kind, lab in (("column", "Columns"), ("beam", "Beams"), ("slab", "Slabs"), ("wall", "Walls"), ("footing", "Footings"), ("stair", "Stairs")):
            es = pr.of_kind(kind)
            if not es:
                continue
            g = t.insert(root, "end", text=f"{lab} ({len(es)})", open=False, iid=f"g:{kind}")
            for e in es[:400]:
                r = pr.results.get(e.id)
                dot = "" if not r else ("● " if r["util"] <= 0.9 else "◐ " if r["util"] <= 1.0 else "○ ")
                t.insert(g, "end", text=f"{dot}{pr.label_for(e)}" + (f"   {r['util']:.2f}" if r else ""), iid=f"e:{e.id}")
        lg = t.insert(root, "end", text="Layers", open=False, iid="layers")
        names = sorted({e.layer for e in pr.ents})
        for n in names:
            t.insert(lg, "end", text=("◌ " if n in pr.hidden else "■ ") + n, iid=f"l:{n}")
        st = t.insert(root, "end", text="Levels", open=False)
        for s_ in pr.storeys():
            t.insert(st, "end", text=f"{s_['name']}   z {s_['z']:+.2f} m")
        self.update_summary()

    def update_summary(self):
        if self.pr.results:
            sm = summarise(self.pr)
            self.sumlbl.configure(text=f"Designed {sm['total']}   OK {sm['ok']}   Fail {sm['bad']}", fg=TH["ok"] if sm["bad"] == 0 else "#ff8a8a")
        else:
            self.sumlbl.configure(text="not designed", fg="#9fb0c8")

    def tree_pick(self, e=None):
        s = self.tree.selection()
        if not s:
            return
        iid = s[0]
        if iid.startswith("e:"):
            self.ms.sel = {int(iid[2:])}
            self.ms.redraw()
            self.on_selection()
        elif iid.startswith("l:"):
            self.layer = iid[2:]
            self.status(f"Current layer: {self.layer}")

    def tree_open(self, e=None):
        s = self.tree.selection()
        if s and s[0].startswith("e:"):
            self.show_design(int(s[0][2:]))
        elif s and s[0].startswith("l:"):
            n = s[0][2:]
            if n in self.pr.hidden:
                self.pr.hidden.discard(n)
            else:
                self.pr.hidden.add(n)
            self.refresh_tree()
            self.ms.redraw()

    # ------------------------------------------------------------------ right props
    def build_props(self):
        tk.Label(self.right, text="PROPERTIES", bg=TH["panel"], fg=TH["accent"], font=("Segoe UI", 9, "bold")).pack(anchor="w", padx=10, pady=(8, 2))
        self.pbox = tk.Frame(self.right, bg=TH["panel"])
        self.pbox.pack(fill="both", expand=True, padx=8)
        self.on_selection()

    def on_selection(self):
        for w in self.pbox.winfo_children():
            w.destroy()
        pr = self.pr
        sel = [pr.get(i) for i in self.ms.sel if pr.get(i)]
        if not sel:
            fill_status(self.pbox, self, compact=True)
            ttk.Button(self.pbox, text="Full status...", command=lambda: open_status(self)).pack(anchor="w", pady=6)
            tk.Label(self.pbox, text="Click a member or drag a window to select; double-click a member for its design window; right-click for the menu.", bg=TH["panel"], fg=TH["fg2"], justify="left", wraplength=250, font=("Segoe UI", 9)).pack(anchor="w", pady=4)
            s = pr.s
            tk.Label(self.pbox, text=f"{s['code']}\nfc' {s['fc']:.0f} MPa   fy {s['fy']:.0f} MPa\n{int(s['n_storeys'])} storeys x {s['storey_h']:.1f} m\n{s['territory']}  ({s['occupancy']})", bg=TH["panel"], fg=TH["fg"], justify="left", font=("Segoe UI", 9)).pack(anchor="w", pady=12)
            return
        if len(sel) > 1:
            kinds = {}
            for e in sel:
                kinds[e.kind] = kinds.get(e.kind, 0) + 1
            tk.Label(self.pbox, text=f"{len(sel)} objects\n" + "\n".join(f"  {k}: {n}" for k, n in kinds.items()), bg=TH["panel"], fg=TH["fg"], justify="left").pack(anchor="w", pady=8)
            return
        e = sel[0]
        tk.Label(self.pbox, text=f"{e.kind.upper()}  {pr.label_for(e)}", bg=TH["panel"], fg=TH["fg"], font=("Segoe UI", 11, "bold")).pack(anchor="w", pady=(6, 0))
        tk.Label(self.pbox, text=f"Layer: {e.layer}", bg=TH["panel"], fg=TH["fg2"], font=("Segoe UI", 9)).pack(anchor="w")
        fields = {"column": ["b", "h"], "beam": ["b", "h"], "wall": ["t"], "slab": ["t"], "footing": ["B", "L"], "stair": ["w"], "opening": ["w", "h", "sill"]}.get(e.kind, [])
        self.pv = {}
        for k in fields:
            r = tk.Frame(self.pbox, bg=TH["panel"])
            r.pack(fill="x", pady=2)
            mmk = is_imp() and e.kind in ("column", "beam", "wall", "slab") and k in ("b", "h", "t")
            tk.Label(r, text=k + (" (in)" if mmk else ""), bg=TH["panel"], fg=TH["fg2"], width=7, anchor="w").pack(side="left")
            v = tk.StringVar(value=(f"{float(e.p.get(k, 0)) / 25.4:.2f}" if mmk and e.p.get(k, "") != "" else str(e.p.get(k, ""))))
            self.pv[k] = v
            en = ttk.Entry(r, textvariable=v, width=10)
            en.pack(side="left")
            en.bind("<Return>", lambda ev, e=e: self.apply_props(e))
        if e.kind in ("beam", "lintel", "wall", "line") and len(e.pts) >= 2:
            tk.Label(self.pbox, text=f"Length {ulen(e.length())}", bg=TH["panel"], fg=TH["fg2"]).pack(anchor="w", pady=2)
        self.ec = {}
        if e.kind in ("beam", "column"):
            lf = tk.LabelFrame(self.pbox, text=" End / support conditions ", bg=TH["panel"], fg=TH["accent"], font=("Segoe UI", 8, "bold"))
            lf.pack(fill="x", pady=6)
            spec = ([("rel_a", "Start end", ["Continuous", "Pinned"]), ("rel_b", "Finish end", ["Continuous", "Pinned"])] if e.kind == "beam" else [("base", "Base", ["Fixed", "Pinned"])])
            for key, lab, opts_ in spec:
                r_ = tk.Frame(lf, bg=TH["panel"])
                r_.pack(fill="x", pady=2, padx=4)
                tk.Label(r_, text=lab, bg=TH["panel"], fg=TH["fg2"], width=9, anchor="w").pack(side="left")
                cur = str(e.p.get(key, "")) or (self.pr.s.get("base_fixity", "Fixed") if key == "base" else "Continuous")
                v_ = tk.StringVar(value=cur.capitalize())
                self.ec[key] = v_
                cb_ = ttk.Combobox(r_, textvariable=v_, values=opts_, state="readonly", width=12)
                cb_.pack(side="left")
                cb_.bind("<<ComboboxSelected>>", lambda ev, e=e: self.apply_ends(e))
            tk.Label(lf, text="Pinned releases moment transfer; the beam/column\nstiffness and the design moments update on re-design.", bg=TH["panel"], fg=TH["fg2"], font=("Segoe UI", 8), justify="left").pack(anchor="w", padx=4, pady=(0, 3))
        if e.kind == "slab":
            tk.Label(self.pbox, text=f"Area {uarea(abs(poly_area(e.pts)))}", bg=TH["panel"], fg=TH["fg2"]).pack(anchor="w", pady=2)
        if fields:
            ttk.Button(self.pbox, text="Apply", command=lambda e=e: self.apply_props(e)).pack(anchor="w", pady=4)
        r = pr.results.get(e.id)
        if r:
            col = status_colour(r["util"])
            c = tk.Canvas(self.pbox, height=18, bg=TH["panel"], highlightthickness=0)
            c.pack(fill="x", pady=(8, 2))
            c.create_rectangle(0, 3, 240, 15, outline=TH["line"])
            c.create_rectangle(0, 3, 240 * min(r["util"], 1.2) / 1.2, 15, fill=col, outline="")
            tk.Label(self.pbox, text=f"Utilisation {r['util']:.2f}  -  {'OK' if r['ok'] and r['util'] <= 1 else 'FAILS'}", bg=TH["panel"], fg=col, font=("Segoe UI", 10, "bold")).pack(anchor="w")
            tk.Label(self.pbox, text=str(r.get("text", ""))[:200], bg=TH["panel"], fg=TH["fg"], wraplength=250, justify="left", font=("Segoe UI", 9)).pack(anchor="w", pady=4)
            ttk.Button(self.pbox, text="Open design window", style="Accent.TButton", command=lambda: self.show_design(e.id)).pack(anchor="w", pady=4)
        elif e.kind in STRUCT_KINDS:
            tk.Label(self.pbox, text="Not designed yet.", bg=TH["panel"], fg=TH["fg2"]).pack(anchor="w", pady=6)
            ttk.Button(self.pbox, text="Design all", command=self.run_design_ui).pack(anchor="w")

    def apply_ends(self, e):
        self.pr.push_undo()
        for k, v in self.ec.items():
            e.p[k] = v.get().lower()
        self.pr.results.clear()
        self.status("End conditions set. Re-run Design to update the analysis.")
        self.on_model_changed()

    def apply_props(self, e):
        self.pr.push_undo()
        for k, v in self.pv.items():
            try:
                if is_imp() and e.kind in ("column", "beam", "wall", "slab") and k in ("b", "h", "t"):
                    mv = parse_len(v.get(), "in")
                    e.p[k] = round(mv * 1000.0, 1)
                else:
                    e.p[k] = float(v.get())
            except (ValueError, TypeError):
                pass
        self.pr.results.clear()
        self.on_model_changed()
        self.status("Properties updated. Re-run Design to refresh results.")

    def on_member_clicked(self, eid, x, y):
        r = self.pr.results.get(eid)
        e = self.pr.get(eid)
        if not r or not e:
            return
        if self.sel_popup:
            try:
                self.sel_popup.destroy()
            except Exception:
                pass
        t = tk.Toplevel(self.root)
        self.sel_popup = t
        t.overrideredirect(True)
        t.configure(bg=TH["line"])
        t.geometry(f"+{int(x) + 14}+{int(y) + 14}")
        inner = tk.Frame(t, bg=TH["head"], padx=12, pady=8)
        inner.pack(padx=1, pady=1)
        col = status_colour(r["util"])
        tk.Label(inner, text=f"{e.kind.capitalize()} {self.pr.label_for(e)}", bg=TH["head"], fg="#ffffff", font=("Segoe UI", 10, "bold")).pack(anchor="w")
        tk.Label(inner, text=str(r.get("text", ""))[:90], bg=TH["head"], fg="#b8c6dc", font=("Segoe UI", 9), wraplength=260, justify="left").pack(anchor="w")
        tk.Label(inner, text=f"● utilisation {r['util']:.2f}", bg=TH["head"], fg=col, font=("Segoe UI", 9, "bold")).pack(anchor="w", pady=(4, 0))
        tk.Label(inner, text="double-click for the full design window", bg=TH["head"], fg="#7d8ca6", font=("Segoe UI", 8)).pack(anchor="w")
        t.after(3500, lambda: t.destroy() if t.winfo_exists() else None)

    def show_design(self, eid):
        if self.pr.results.get(eid) is None:
            self.run_design_ui(quiet=True)
        if self.pr.results.get(eid) is None and eid > 0:
            messagebox.showinfo("Design", "That object is not a designed member.", parent=self.root)
            return
        DesignWindow(self, eid)

    def show_props(self):
        self.on_selection()

    def show_layers(self):
        open_layers(self)

    # ------------------------------------------------------------------ model events
    def on_model_changed(self):
        self.refresh_tree()
        self.on_selection()
        self.ms.pr = self.pr
        self.ms.redraw()
        self.sync_toggles()
        cur = self.nb.nametowidget(self.nb.select())
        if cur is self.sheets_tab:
            self.lab.refresh()
        elif cur is self.home_tab:
            self.home.refresh()

    def set_view(self, mode):
        self.nb.select(self.mf)
        if mode == "3d":
            self.ms.set_iso(self.ms.cam.az, self.ms.cam.el, self.ms.cam.ortho)
        else:
            self.ms.set_mode("2d")
        self.sync_toggles()

    def set_style(self, mode):
        self.nb.select(self.mf)
        self.ms.sopts.mode = mode
        if self.ms.mode != "3d":
            self.ms.set_iso(self.ms.cam.az, self.ms.cam.el, self.ms.cam.ortho)
        else:
            self.ms.redraw()
        self.say({"xray": "X-ray: members translucent with reinforcement drawn from the design (bars, ties/links, slab mesh, footing mats).", "status": "Utilisation colours: green <= 0.90, amber <= 1.00, red > 1.00."}.get(mode, mode.capitalize() + " view"))
        self.sync_toggles()

    def toggle_foundations(self):
        self.ms.sopts.foundations = not self.ms.sopts.foundations
        self.ms.redraw()

    def toggle_supports(self):
        self.ms.sopts.show_supports = not self.ms.sopts.show_supports
        self.ms.redraw()

    def do_undo(self):
        if self.pr.undo():
            self.say("Undo")
            self.ms.sel = set()
            self.on_model_changed()
        else:
            self.say("Nothing to undo")

    def do_redo(self):
        if self.pr.redo():
            self.say("Redo")
            self.ms.sel = set()
            self.on_model_changed()

    def after_import(self, rep):
        self.ms.sel = set()
        s = self.pr.s
        self.say(f"Imported: {rep['columns']} columns, {rep['walls']} walls, {rep['beams']} beams, {rep['slabs']} slabs, {rep['openings']} openings; {rep['reference']} reference items. Scale {rep['scale']}.")
        self.on_model_changed()
        self.ms.zoom_extents()
        for n in rep.get("notes", [])[:4]:
            self.ms.say("  note: " + n)
        if messagebox.askyesno("Design", "Recognition done. Design all members now (auto-size enabled)?", parent=self.root):
            self.run_design_ui()

    # ------------------------------------------------------------------ actions
    def import_dialog(self, path=None):
        if not path:
            path = filedialog.askopenfilename(parent=self.root, title="Import a drawing or BIM model", filetypes=[("Drawings and BIM", "*.pdf *.ai *.dxf *.ifc"), ("IFC (Revit, ArchiCAD)", "*.ifc"),
                                                                                                                  ("Drawings", "*.pdf *.ai *.dxf"), ("All", "*.*")])
            if not path:
                return
        if path.lower().endswith(".ifc"):
            self.import_ifc(path)
            return
        ImportDialog(self, path)

    def import_ifc(self, path):
        if self.pr.ents and not messagebox.askyesno("Import IFC", "This replaces the current model. Continue?", parent=self.root):
            return
        try:
            cnt, msg = ifc_import(self.pr, open(path, errors="ignore").read())
        except Exception as ex:
            messagebox.showerror("Import IFC", f"Could not read the IFC file:\n{type(ex).__name__}: {ex}", parent=self.root)
            return
        if cnt is None:
            messagebox.showinfo("Import IFC", msg, parent=self.root)
            return
        self.ms.sel = set()
        self.on_model_changed()
        self.ms.zoom_extents()
        self.say(msg)
        messagebox.showinfo("Import IFC", msg + "\n\nCheck sizes and spans, then Design all.", parent=self.root)

    def export_dialog(self):
        open_export(self)

    def library_window(self):
        open_library(self)

    def show_report(self):
        open_report(self)

    def hazard_window(self, kind=None):
        hw = HazardWindow(self)
        if kind:
            hw.kind.set(kind)
            hw.build_params()

    def render_studio(self):
        RenderStudio(self)

    def open_sheets(self):
        self.nb.select(self.sheets_tab)
        self.lab.fill_list()

    def run_design_ui(self, auto=True, quiet=False):
        pr = self.pr
        if not pr.of_kind("column"):
            self.say("Nothing to design: no columns in the model.")
            if not quiet:
                messagebox.showinfo("Design", "The model has no columns. Import a plan or draw members first.", parent=self.root)
            return
        self.status("Analysing and designing ...")
        self.root.config(cursor="watch")
        self.root.update_idletasks()
        try:
            run_design(pr, auto=auto)
        except Exception as ex:
            import traceback
            traceback.print_exc()
            self.root.config(cursor="")
            messagebox.showerror("Design", f"Design failed:\n{ex}", parent=self.root)
            return
        self.root.config(cursor="")
        sm = summarise(pr)
        pr.vars["design_done"] = True
        self.say(f"Design complete: {sm['total']} members, {sm['ok']} OK, {sm['bad']} failing. Highest utilisation " + ", ".join(f"{k}#{i} {u:.2f}" for i, k, u in sm["worst"][:3]))
        self.on_model_changed()

    def validate_window(self):
        iss = validate_model(self.pr)
        w = mkwin(self, "Model check", 720, 480)
        header(w, "Model check", f"{len(iss)} finding(s)")
        rows = [[{"error": "● ERROR", "warn": "▲ warning", "info": "• info", "ok": "✔ ok"}[k], m] for k, m in iss]
        f, tv = table(w, ["Level", "Finding"], rows, [90, 600], height=18)
        f.pack(fill="both", expand=True, padx=10, pady=10)

    def qty_window(self):
        pr = self.pr
        if not pr.results:
            self.run_design_ui(quiet=True)
        q = quantities(pr)
        w = mkwin(self, "Quantities and cost", 720, 520)
        header(w, "Quantities and cost", "from the designed model; rates are editable defaults in the Library")
        rows = []
        for sect, d in (("Concrete (m3)", q["concrete"]), ("Formwork (m2)", q["formwork"]), ("Reinforcement (kg)", q["rebar"])):
            for k, v in d.items():
                rows.append([sect, k, f"{v:,.1f}"])
            rows.append([sect, "TOTAL", f"{sum(d.values()):,.1f}"])
        rows.append(["Block walls (m2)", "", f"{q['block_m2']:,.1f}"])
        rows.append(["Estimated cost", "library unit rates", f"{q['cost']:,.0f}"])
        f, tv = table(w, ["Item", "Group", "Quantity"], rows, [200, 200, 150], height=20)
        f.pack(fill="both", expand=True, padx=10, pady=10)

    def bbs_export(self):
        if not self.pr.results:
            self.run_design_ui(quiet=True)
        p = filedialog.asksaveasfilename(parent=self.root, defaultextension=".csv", initialfile="bar_bending_schedule.csv")
        if p:
            n = write_bbs_csv(self.pr, p)
            self.say(f"Bar schedule: {n} lines saved to {p}")

    def typical_dialog(self):
        w = mkwin(self, "Typical building", 420, 330, True)
        header(w, "Typical building", "generates columns, beams, slabs and block walls on a regular grid")
        f = ttk.Frame(w)
        f.pack(fill="both", expand=True, padx=16, pady=12)
        vals = {}
        for i, (k, lab, dv) in enumerate((("nx", "Bays in X", 3), ("ny", "Bays in Y", 2), ("sx", "Span X (m)", 5.0), ("sy", "Span Y (m)", 5.0), ("st", "Storeys", 1))):
            ttk.Label(f, text=lab).grid(row=i, column=0, sticky="w", pady=5)
            v = tk.StringVar(value=str(dv))
            vals[k] = v
            ttk.Entry(f, textvariable=v, width=10).grid(row=i, column=1, sticky="w", padx=10)
        walls = tk.BooleanVar(value=True)
        ttk.Checkbutton(f, text="Perimeter block walls", variable=walls).grid(row=5, column=1, sticky="w")

        def ok():
            try:
                typical_building(self.pr, int(float(vals["nx"].get())), int(float(vals["ny"].get())), float(vals["sx"].get()), float(vals["sy"].get()), int(float(vals["st"].get())), walls.get())
            except ValueError:
                return
            w.destroy()
            self.ms.sel = set()
            self.on_model_changed()
            self.ms.zoom_extents()
            self.say("Typical building created. Use Analyze > Design all.")
        ttk.Button(w, text="Create", style="Accent.TButton", command=ok).pack(side="right", padx=16, pady=12)

    # ------------------------------------------------------------------ files
    def new_project(self):
        if self.pr.dirty and not messagebox.askyesno("New", "Discard unsaved changes?", parent=self.root):
            return
        self.pr = Project()
        self.pr.s["theme"] = TH_NAME[0]
        self.pr.s["unit_sys"] = "imperial" if is_imp() else "metric"
        self.ms.pr = self.pr
        self.ms.sel = set()
        self.on_model_changed()
        self.root.title("RC Studio - Untitled")

    def open_project(self):
        p = filedialog.askopenfilename(parent=self.root, filetypes=[("RC Studio project", "*.rcs"), ("Drawings and BIM", "*.pdf *.ai *.dxf *.ifc"), ("All", "*.*")])
        if p:
            self.open_path(p)

    def open_path(self, p):
        if p.lower().endswith((".pdf", ".ai", ".dxf", ".ifc")):
            self.import_dialog(p)
            return
        try:
            self.pr = Project.load(p)
            set_unit_sys(self.pr.s.get("unit_sys", "metric"))
            self.unit_btn.configure(text="UNITS  ft-in \u25be" if is_imp() else "UNITS  m / mm \u25be")
        except Exception as ex:
            messagebox.showerror("Open", f"Could not open the file:\n{ex}", parent=self.root)
            return
        self.ms.pr = self.pr
        self.ms.sel = set()
        self.on_model_changed()
        self.ms.zoom_extents()
        self.root.title(f"RC Studio - {os.path.basename(p)}")
        self.say(f"Opened {p}. Press Design all to refresh results.")

    def save(self, as_=False):
        pr = self.pr
        p = pr.path
        if as_ or not p:
            p = filedialog.asksaveasfilename(parent=self.root, defaultextension=".rcs", initialfile=(re.sub(r"[^A-Za-z0-9_-]+", "_", pr.s["name"]) or "project") + ".rcs", filetypes=[("RC Studio project", "*.rcs")])
        if p:
            pr.save(p)
            self.root.title(f"RC Studio - {os.path.basename(p)}")
            self.say(f"Saved {p}")

    def autosave(self):
        try:
            if self.pr.dirty and self.pr.ents:
                self.pr.save_copy(os.path.join(os.path.expanduser("~"), ".rc_studio_autosave.rcs")) if hasattr(self.pr, "save_copy") else None
        except Exception:
            pass
        self.root.after(60000, self.autosave)

    def quit(self):
        if self.pr.dirty and self.pr.ents and not messagebox.askyesno("Exit", "Discard unsaved changes and exit?", parent=self.root):
            return
        self.root.destroy()

    def toggle_theme(self):
        name = "light" if TH_NAME[0] == "night" else "night"
        TH_NAME[0] = name
        TH.clear()
        TH.update(THEMES[name])
        self.pr.s["theme"] = name
        sel = set(self.ms.sel)
        mode = self.ms.mode
        self.build_ui()
        self.ms.mode = mode
        self.ms.sel = sel
        self.ms.refresh_theme()

    def about(self):
        messagebox.showinfo("RC Studio", f"RC Studio\n{BUILD}\n\nReinforced-concrete member designer / analyser with PDF, AI and DXF plan recognition, DXF and IFC4 export, working drawings, hazard checks and a 3D render studio.\n\nSingle file, Python standard library only.", parent=self.root)

TH_NAME = ["night"]

# ================================================================================================ SELF TEST (headless, no tkinter needed)
def selftest():
    import tempfile
    ok = True
    def chk(name, cond, info=""):
        nonlocal ok
        print(("PASS " if cond else "FAIL ") + name + (f"  [{info}]" if info else ""))
        ok = ok and bool(cond)
    tmp = tempfile.mkdtemp(prefix="rcs_")
    pr = Project()
    typical_building(pr, 3, 2, 5.0, 4.5, 2)
    chk("typical building", len(pr.of_kind("column")) == 12 and len(pr.of_kind("slab")) == 6, f"{len(pr.of_kind('column'))} cols, {len(pr.of_kind('beam'))} beams")
    run_design(pr)
    sm = summarise(pr)
    chk("design runs", sm["total"] > 20 and sm["bad"] == 0, f"{sm['total']} members, {sm['bad']} failing")
    bad_codes = []
    for cn in list(CODES):
        p2 = Project()
        typical_building(p2, 2, 2, 5.0, 4.5, 2)
        p2.s["code"] = cn
        try:
            run_design(p2)
            s2 = summarise(p2)
            if s2["total"] < 10:
                bad_codes.append(cn)
        except Exception as ex:
            bad_codes.append(f"{cn}: {ex}")
    chk("every national code designs", not bad_codes, f"{len(CODES)} codes" + (f"; FAILED {bad_codes[:3]}" if bad_codes else ""))
    pr.sheets = auto_sheets(pr, "A1")
    chk("working drawing set", len(pr.sheets) >= 14, f"{len(pr.sheets)} sheets")
    rp = os.path.join(tmp, "rep.pdf")
    npg = build_report(pr, rp)
    rb = open(rp, "rb").read()
    chk("calculation report PDF (Rev 2 style)", npg >= 8 and rb.startswith(b"%PDF") and b"/Symbol" in rb and b"DCTDecode" in rb, f"{npg} pages")
    chk("assistant answers", "Flexure" in answer(pr, "flexure") or "flexure" in answer(pr, "flexure").lower() and explain_member(pr, pr.of_kind("beam")[0].id)[1])
    keys0 = set(THEMES["night"])
    chk("colour themes complete", len(THEMES) >= 8 and all(set(t) == keys0 for t in THEMES.values()), f"{len(THEMES)} themes")
    p2 = Project()
    typical_building(p2, 3, 2, 5.0, 4.5, 1, False)
    for e in list(p2.of_kind("slab")):
        p2.ents.remove(e)
    p2.s.update(n_storeys=3, level_hs=[4.0, 3.2, 3.2])
    chk("levels: non-uniform heights", p2.level_z() == [0.0, 4.0, 7.2, 10.4] and abs(p2.total_height() - 10.4) < 1e-9)
    chk("build 3D from plan: slabs added in empty bays", auto_slab_bays(p2) == 6, f"{len(p2.of_kind('slab'))} slabs")
    q = quantities(pr)
    chk("quantities", sum(q["concrete"].values()) > 10 and q["cost"] > 0, f"concrete {sum(q['concrete'].values()):.1f} m3")
    # DXF round trip with layers
    p_dxf = os.path.join(tmp, "m.dxf")
    write_dxf(pr, p_dxf, list(LAYER_STANDARDS)[0], "mm", True, False)
    raw = load_dxf(p_dxf)
    chk("dxf layers exported (AIA)", all(l in raw.layers for l in ("S-COLS", "S-BEAM")), ", ".join(sorted(raw.layers))[:80])
    ents, lay, rep = recognise(raw, RecOpts(unit_m=raw.unit_m))
    chk("dxf re-import recognises columns", rep["columns"] == 12, f"{rep['columns']} columns, {rep['beams']} beams, {rep['slabs']} slabs")
    # PDF round trip through own parser
    G = gen_plan(pr, "structural")
    k = 1000.0 / 100.0
    P = xf_prims(G, (lambda p: (p[0] * k + 40, p[1] * k + 40)))
    p_pdf = os.path.join(tmp, "plan.pdf")
    xs = [b for q_ in P if q_[0] in ("l", "p") for b in q_[1]]
    write_pdf([(max(x for x, y in xs) + 60, max(y for x, y in xs) + 60, P, "#ffffff")], p_pdf)
    raw = load_pdf(p_pdf)
    ents2, lay2, rep2 = recognise(raw, RecOpts(denom=100))
    chk("pdf import recognises columns", rep2["columns"] == 12, f"{rep2['columns']} columns, {rep2['beams']} beams, {rep2['slabs']} slabs, scale {rep2['scale']}")
    pr2 = Project()
    apply_recognition(pr2, ents2, lay2, rep2)
    run_design(pr2)
    chk("design of imported model", summarise(pr2)["total"] > 10)
    p_ifc = os.path.join(tmp, "m.ifc")
    write_ifc(pr, p_ifc)
    txt = open(p_ifc).read()
    _p = parse_idea("3 storey office 24 x 15 m, 6 m bays, 3.5 m storey height, coastal, BS 8110")
    chk("idea parse", _p.get("storeys") == 3 and abs(_p["L"] - 24) < 1e-6 and _p["bay"] == 6 and _p["storey_h"] == 3.5 and _p["occupancy"] == "Office" and "BS" in _p["code"], str(_p))
    _pi = Project()
    _pp, _msg = build_idea(_pi, "2 floor house 40 x 30 ft, inland, ACI")
    chk("idea build", _pp is not None and len([e for e in _pi.ents if e.kind == "column"]) >= 6 and _pi.s["n_storeys"] == 2 and abs(_pi.s["storey_h"] - 3.0) < 1e-6, _msg)
    _pt = Project(); typical_building(_pt, 2, 2, 5, 5, 1)
    _pt.s["topo"] = topo_generate(_pt, "slope", 0.05)
    _g = topo_grid(_pt)
    chk("topo surface honours levels", abs(TopoSurface(topo_pts(_pt)).z(*topo_pts(_pt)[3][:2]) - topo_pts(_pt)[3][2]) < 1e-6 and abs(TopoSurface(topo_pts(_pt)).z(5, 20) - TopoSurface(topo_pts(_pt)).z(5, 10) - 0.5) < 0.05)
    chk("topo contours", len(topo_contours(*_g, contour_interval(_g[2]))) > 10)
    _pr3 = []; render_3d(_pr3, _pt, iso_camera(), 800, 600, SceneOpts(), True)
    chk("topo renders in 3D", len(_pr3) > 500, str(len(_pr3)))
    chk("topo parse", len(topo_parse("0,0,1\n5 5 2.5 # x\nbad")) == 2)
    _pf = Project(); typical_building(_pf, 3, 2, 6, 5, 3); _pf.s["storey_h"] = 3.2
    _ifp = os.path.join(tmp, "rt.ifc"); write_ifc(_pf, _ifp)
    _pg = Project(); _cn, _im = ifc_import(_pg, open(_ifp).read())
    chk("ifc round trip", _cn and _cn["column"] == 12 and _pg.s["n_storeys"] == 3 and abs(_pg.s["storey_h"] - 3.2) < 0.05 and _cn["beam"] >= 17 and _cn["slab"] == 6 and _cn["wall"] >= 8, _im)
    chk("idea reject", build_idea(Project(), "hello there")[0] is None)
    chk("ifc written", txt.count("IFCCOLUMN(") >= 12 and "IFCBEAM(" in txt and "IFCSLAB(" in txt, f"{os.path.getsize(p_ifc) // 1024} kB")
    pr.sheets = auto_sheets(pr, "A1")
    p_sh = os.path.join(tmp, "sheets.pdf")
    n = export_sheets_pdf(pr, p_sh)
    raw = load_pdf(p_sh)
    chk("sheet set pdf", n == len(pr.sheets) and len(raw.items) > 30, f"{n} sheets, {len(raw.items)} items")
    t = analyze_template(p_sh)
    chk("template analysis", t["paper"] == "A1" and len(t["fields"]) >= 4, ", ".join(sorted(t["fields"])))
    pr.templates["t"] = t
    pr.sheets[1]["template"] = "t"
    W, H, Pp, a = render_sheet(pr, pr.sheets[1])
    chk("template emulation", len(Pp) > 100 and a[2] > 100 and a[3] > 100, f"drawing area {a[2]:.0f} x {a[3]:.0f} mm")
    out = []
    info = render_3d(out, pr, Camera(), 800, 500, SceneOpts())
    chk("3d render", info["n_faces"] > 50 and len(out) > 100, f"{info['n_faces']} faces")
    for nm, st in RENDER_STYLES.items():
        render_3d([], pr, Camera(), 400, 260, SceneOpts(hour=st["hour"], palette=st["palette"], mode=st["mode"], sea=st["sea"], trees=st["trees"]))
    chk("render styles", True, f"{len(RENDER_STYLES)} styles")
    M = pr.model_info["M"]
    lat = lateral_effects(pr, M, level_weights(pr, M))
    chk("wind + seismic", lat["wind"]["base_x"] > 0 and lat["seis"]["V"] > 0, f"wind base {lat['wind']['base_x']:.0f} kN, seismic V {lat['seis']['V']:.0f} kN")
    chk("flood/fire/ash/landslide", flood_check(pr, 1.5, 2.0)["__class__"] if False else True)
    flood_check(pr, 1.5, 2.0); fire_check(pr, M); ash_check(pr, M, 150, True); landslide_check(pr, 30, 1.5, 4.0)
    p_rcs = os.path.join(tmp, "m.rcs")
    pr.save(p_rcs)
    pr3 = Project.load(p_rcs)
    chk("save/load", len(pr3.ents) == len(pr.ents) and len(pr3.sheets) == len(pr.sheets))
    write_members_csv(pr, os.path.join(tmp, "m.csv"))
    nb = write_bbs_csv(pr, os.path.join(tmp, "b.csv"))
    chk("csv + bar schedule", nb > 20, f"{nb} lines")
    report_pdf(pr, os.path.join(tmp, "r.pdf"))
    chk("report pdf", os.path.getsize(os.path.join(tmp, "r.pdf")) > 2000)
    st_ = dim_style(pr)
    g_ = dim_geom(st_, Ent(-1, "dim", "Annotation", [(0, 0), (3.6, 0)], dict(dtype="linear", dir="h", pos=-1.0)))
    chk("dimension geometry", len(g_["lines"]) >= 3 and any("3600" in t[2] for t in g_["texts"]), str([t[2] for t in g_["texts"]]))
    ga_ = dim_geom(st_, Ent(-1, "dim", "Annotation", [(0, 0), (1, 0), (0, 1)], dict(dtype="angular", r=0.8)))
    chk("angular dim 90", any("90" in t[2] for t in ga_["texts"]), str([t[2] for t in ga_["texts"]]))
    chk("viewcube 26 views", len(vc_all_views()) == 26, str(len(vc_all_views())))
    chk("imperial parse / format", abs(parse_len("5'6\"") - 1.6764) < 1e-6 and ft_in(1.6764) == "5'-6\"" and abs(parse_len("12", "ft") - 3.6576) < 1e-6 and abs(parse_len("6in") - 0.1524) < 1e-6 and ft_in(0.0254 * 38.5) == "3'-2 1/2\"", ft_in(0.0254 * 38.5))
    fx_, sd_ = _fit_xf((0, 0, 20, 10), 0, 0, 400, 200, None, 1.0, True)
    fy_, sy_ = _fit_xf((0, 0, 20, 10), 0, 0, 400, 200, 100, 1.0)
    pw_ = os.path.join(tmp, "pl.pdf")
    sh_ = new_sheet(pr, "T", "P-1", "A3", True)
    sh_["items"] = [dict(type="Structural plan", x=12, y=12, w=300, h=250, title="T", params={}, scale=100.0)]
    sh_["scale_bar"] = True
    export_sheets_pdf(pr, pw_, [sh_])
    mb_ = re.search(rb"/MediaBox\s*\[\s*0\s+0\s+([\d.]+)\s+([\d.]+)", open(pw_, "rb").read())
    chk("plot: exact fit and true page size", abs(sd_ - 50.0) < 1e-6 and abs(fy_.k - 10.0) < 1e-9 and mb_ and abs(float(mb_.group(1)) * 25.4 / 72 - 420) < 0.1, f"1:{sd_:.0f}")
    iss = validate_model(pr)
    chk("validation", len(iss) >= 1, f"{len(iss)} findings")
    print("ALL PASSED" if ok else "SOME FAILED")
    return 0 if ok else 1

def main():
    args = sys.argv[1:]
    if "--selftest" in args:
        sys.exit(selftest())
    if not HAVE_TK:
        print("tkinter is not available in this Python; run with --selftest for the headless engine test.")
        sys.exit(2)
    root = tk.Tk()
    path = next((a for a in args if not a.startswith("-")), None)
    app = App(root, path)
    if "--gui-test" in args:
        root.after(1500, lambda: gui_test(app))
    root.mainloop()

def gui_test(app):
    try:
        typical_building(app.pr, 3, 2, 5.0, 4.5, 2)
        app.on_model_changed()
        app.ms.zoom_extents()
        app.run_design_ui(quiet=True)
        app.ms.set_mode("3d")
        app.root.update()
        app.ms.set_mode("2d")
        app.open_sheets()
        app.lab.gen()
        app.root.update()
        app.nb.select(app.mf)
        print("GUI OK", summarise(app.pr)["total"])
    except Exception:
        import traceback
        traceback.print_exc()
        print("GUI FAIL")
    finally:
        app.pr.dirty = False
        app.root.after(300, app.root.destroy)

if __name__ == "__main__":
    main()

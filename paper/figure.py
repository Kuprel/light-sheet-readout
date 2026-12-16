# /// script
# requires-python = ">=3.11"
# dependencies = ["reportlab>=4.0,<5"]
# ///
"""Draw the paper's vector plot in the logarithmic coordinate v.
No quadrature output is used in a proof. Run with uv run paper/figure.py.
"""
from math import cos, expm1, fsum, log, pi, sinh
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

INFO = log(2) + 0.25 * log(0.25) + 0.75 * log(0.75)
MASS = 1 / 630


def rule(n):
    """Gauss-Legendre nodes and weights on [0,1]."""
    assert n % 2 == 0
    for i in range(1, n // 2 + 1):
        z = cos(pi * (i - 0.25) / (n + 0.5))
        for _ in range(20):
            p, q = 1.0, 0.0
            for k in range(1, n + 1):
                p, q = ((2*k-1)*z*p - (k-1)*q)/k, p
            dp = n*(z*p - q)/(z*z - 1)
            if abs(p/dp) < 5e-16:
                break
            z -= p/dp
        else:
            raise ArithmeticError("Legendre root failed to converge")
        weight = 1 / ((1-z*z)*dp*dp)
        yield (1-z)/2, weight
        yield (1+z)/2, weight


def diagonal(v, w):
    return 2*v*(1-v)*w*(1-w)*(v*w + (1-v)*(1-w))


def bound(r):
    return 24*pi*pi/r**2


def area_integrator(n):
    nodes = list(rule(n))
    assert abs(fsum(w * (v*(1-v))**4 for v, w in nodes) - MASS) < 1e-14
    assert abs(fsum(w * diagonal(v, v) for v, w in nodes) - 24*MASS) < 1e-14
    pairs = [(1-v, 1-w, (v-w)/2, a*b*diagonal(v, w)*(1 if v == w else 2))
             for v, a in nodes for w, b in nodes if w <= v]

    def area(r):
        # Symmetrize the optical weight. Use expm1 for accuracy at the cut.
        return fsum(c * (-expm1(-r*v) - expm1(-r*w)) / 2
                    * (r*t/sinh(r*t) if t else 1)
                    for v, w, t, c in pairs)/(MASS*r)
    return area


def plot():
    area = area_integrator(160)
    check = area_integrator(240)
    for r in [25, 35, 40, 42, 45, 50, 60, 75, 100]:
        val = area(r)
        print(f"R={r:3d}   area={val:.10f}   bound={bound(r):.10f}   information={INFO:.10f}")
        assert abs(val - check(r)) < 2e-10
        assert 0 < val < bound(r)
    assert bound(50) < INFO

    c = Canvas(str(Path(__file__).with_name("readout.pdf")),
               pagesize=(462, 155), invariant=True)
    c.setTitle("Light-sheet area loss and detector information")
    c.setAuthor("Brett Kuprel")
    navy, teal, rust, gray, grid = map(HexColor, ["#192f42", "#006f6a", "#a34925", "#486072", "#d4dddf"])
    left, right = 31, 451
    x = lambda r: left+(right-left)*(r-25)/75
    y = lambda a: 23 + 281*a
    def label(u, v, value, color=gray, pos="mid", size=9, bold=False):
        c.setFillColor(color)
        c.setFont("Helvetica-Bold" if bold else "Helvetica", size)
        {"mid": c.drawCentredString, "right": c.drawRightString, "left": c.drawString}[pos](u,v,value)
    def line(u, v, end, top, color, wid=0.55):
        c.setLineWidth(wid)
        c.setStrokeColor(color)
        c.line(u,v,end,top)

    for b in [0, 0.1, 0.2, 0.3, 0.4]:
        line(left,y(b),right,y(b),grid if b else gray)
        label(24,y(b)-3,f"{b:.1f}",pos="right")
    for r in [25,30,40,50,60,70,80,90,100]:
        line(x(r),y(0),x(r),y(0)-3,gray)
        label(x(r),8,str(r))
    label(left,143,"Nats",navy,"left",9,True)
    label(right,143,"Mode parameter R",navy,"right",9,True)

    def curve(vals, color, width, dash=()):
        c.setDash(dash)
        p=c.beginPath()
        for i,(r,z) in enumerate(vals):
            (p.moveTo if i==0 else p.lineTo)(x(r), y(z))
        c.setStrokeColor(color)
        c.setLineWidth(width)
        c.drawPath(p)
        c.setDash([])
    curve([(25,INFO),(100,INFO)],rust,1.25,(5,3))
    curve([(25+i/4,bound(25+i/4)) for i in range(301)],navy,1.1,(2,2))
    values=[(25+i/2,area(25+i/2)) for i in range(151)]
    curve(values,teal,1.65)
    a=area(50)
    c.setFillColor(teal)
    c.circle(x(50),y(a),2.55,stroke=0,fill=1)
    label(x(100)-2,y(INFO)+5,"Detector information",rust,"right",9,True)
    line(x(30),y(bound(30))+2,x(34),y(.319),navy,.75)
    label(x(34.5),y(.319)-3,"Analytic upper bound",navy,"left",9,True)
    line(x(50)+1,y(a)-3,x(48),y(.033),teal,.75)
    label(x(47.5),y(.03)-2,"Area loss",teal,"right",9,True)
    c.showPage()
    c.save()


if __name__ == "__main__":
    plot()

"""Regenerate the vector coordinates used in Figure 2. Python 3.10+, standard library."""
from math import expm1, log, log1p, isclose
from pathlib import Path

def root(v, j):
    a, b = 1., 1.+v
    for _ in range(65):
        L = (a+b)*.5
        z = log(v/L)
        geom = j if z == 0 else (float('inf') if z*j > 700 else expm1(j*z)/expm1(z))
        if L < geom:
            a = L
        else:
            b = L
    return (a+b)*.5

def rate(x):
    if x == 1:
        return 0.
    k = int(x)
    D = log(x)
    f = log(root(1/x,k))
    if k == x:
        return (D+f)/2
    g,h = (log(root(x,j)) for j in (k,k+1))
    w = (D-g)/(h-g)
    assert -1e-7 <= w <= 1+1e-7
    return (D+f+w*(log(root(1/x,k+1))-f))/2

def main():
    from example import formula
    for j in range(1,61):
        for r in (0.,.01,.50,.99):
            assert isclose(rate(j+r),formula(j+r,j)[0],rel_tol=1e-11,abs_tol=1e-12)
    grid = sorted({(400-i)/i for i in range(1,201)} | {float(i) for i in range(1,101)}
                  | {10000.,5000.,2000.,1000.,800.,600.,500.,300.,250.,150.})
    pts = [(100/(1+x),rate(x)) for x in grid]
    assert all(a[1]<b[1] for a,b in zip(pts,pts[1:]))
    dst = Path(__file__).resolve().parent
    rows = list(reversed(pts))+[(100-p,e) for p,e in pts[1:]]
    (dst/'curve.csv').write_text('accuracy_percent,exponent\n'+'\n'.join(
        f'{p:.10f},{e:.10f}' for p,e in rows)+'\n',encoding='ascii')
    tex = []
    for sign,color in [(0,'copper'),(1,'sea')]:
        def pt(p,e):
            return f'({100-p if sign else p:.6f},{e:.7f})'
        tex.append(r'\draw['+color+',line width=1.35pt,->] plot coordinates {\n'+
                   '\n'.join(pt(p,e) for p,e in pts)+'};')
        for k in (2,3,4,5,6,7,8,9):
            tex.append(r'\fill['+color+'] '+pt(100/(k+1),rate(k))+' circle[radius=1.65pt];')
        for k in (2,3):
            tex.append(r'\node[fill=white,above=7pt,text='+color+'] at '+pt(100/(k+1),rate(k))+
                       ' {$'+str(k if sign else 1)+'/'+str(k+1)+'$};')
    (dst/'curve.tex').write_text('\n'.join(tex)+'\n',encoding='ascii')
    print(len(rows),'points. 240 comparisons with the direct recurrence passed.')
if __name__ == '__main__':
    main()

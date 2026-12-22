"""Small independent numerical checks. Uses the Python standard library only.
Floating-point outputs illustrate the theorem and are not proof certificates.
"""
from math import log, fsum, factorial, isclose
from itertools import product

def root(v, j):
    # Evaluate the sum by Horner's rule. Root in [1,1+v].
    a,b = 1., 1.+v
    for _ in range(70):
        t = (a+b)/2
        s = 1.
        for i in range(j-1):
            s = 1.+v/t*s
        if s>t: a=t
        else: b=t
    return (a+b)/2

def coords(x,j):
    return log(root(x,j)),log(root(1/x,j))

def formula(x,k):
    g,f = coords(x,k)
    h,u = coords(x,k+1)
    w = (log(x)-g)/(h-g)
    return (log(x)+f+w*(u-f))/2,w

def block(word,v):
    z = [1.]
    for width in word:
        z.append(fsum(v**i*z[-1-i] for i in range(width)))
    return log(z[-1])/len(word)

def main():
    for m in range(2,61):
        exact = (log(m)+log(root(1/m,m)))/2
        for k in (m-1,m):
            if not isclose(formula(m,k)[0],exact,rel_tol=1e-12):
                raise ValueError((m,k))
    print('Two adjacent expressions agree with the endpoint formula at integer odds 2 to 60.')
    x = 7/2
    g,f = coords(x,3)
    h,u = coords(x,4)
    E,w = formula(x,3)
    print('At p=7/9, x=7/2, k=3')
    print('g3 f3 g4 f4',g,f,h,u)
    print('weight on window 4',w,'E',E,'log(10)/E',log(10)/E)
    beta = (u-f)/(h-g)
    n = 8
    best = (-float('inf'),())
    count = 0
    for word in product(*(range(1,i+1) for i in range(1,n+1))):
        score = block(word,1/x)-f-beta*(block(word,x)-g)
        best = max(best,(score,word))
        count += 1
    print('Length 8 blocks tested',count,'largest signed excess',best[0],'at',best[1])
    if count != factorial(n) or best[0] > 1e-12:
        raise ValueError('Inspect the numerical example')
if __name__=='__main__':
    main()


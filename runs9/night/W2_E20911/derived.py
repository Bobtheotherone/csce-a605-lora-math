"""Derived loop M' (z (.)' c := c / rho(z)) of the small relaxed models; test star0, SQ, CIP on M, M', M''. Tiny, pure Python."""
import sys
sys.path.insert(0, 'runs9/night/W2_E20911')
from readmodel import read
def info(tab, e=0):
    n = len(tab)
    rho = [tab[x].index(e) for x in range(n)]
    lam = [[tab[y][x] for y in range(n)].index(e) for x in range(n)]
    return n, rho, lam
def derived(tab, e=0):
    n, rho, lam = info(tab, e)
    # z .' c = w  with  w o rho(z) = c
    d = [[None]*n for _ in range(n)]
    for z in range(n):
        for w in range(n):
            d[z][tab[w][rho[z]]] = w
    return d
def props(tab, e=0):
    n, rho, lam = info(tab, e)
    R = range(n)
    star0 = all(tab[tab[tab[z][u]][u]][rho[z]] == tab[u][u] for z in R for u in R)
    sq = all(tab[u][u] == lam[lam[u]] for u in R)
    sqpts = [u for u in R if tab[u][u] == lam[lam[u]]]
    cip = all(tab[tab[x][y]][rho[x]] == y for x in R for y in R)
    comm = all(tab[x][y] == tab[y][x] for x in R for y in R)
    isloop = all(tab[e][x] == x and tab[x][e] == x for x in R)
    sqbij = len(set(tab[u][u] for u in R)) == n
    return dict(loop=isloop, star0=star0, SQ=sq, SQpoints=sqpts, CIP=cip, comm=comm, sqbij=sqbij)
for f in sys.argv[1:]:
    n, tab, consts = read(f)
    print(f.split('/')[-1], 'order', n)
    t = tab
    for name in ["M", "M'", "M''", "M'''"]:
        print('  ', name, props(t))
        t = derived(t)

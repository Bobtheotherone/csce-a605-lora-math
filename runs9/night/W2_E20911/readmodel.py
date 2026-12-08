"""Parse a Vampire FMB model (binary function m, constants) from a vmrun output file. Light, pure Python."""
import re, sys
def read(path, fn='m'):
    txt = open(path).read()
    n = len(set(re.findall(r"tff\('declare_\$i(\d+)'", txt)))
    tab = [[None]*n for _ in range(n)]
    for a,b,c in re.findall(fn + r"\('fmb_\$i_(\d+)','fmb_\$i_(\d+)'\) = 'fmb_\$i_(\d+)'", txt):
        tab[int(a)-1][int(b)-1] = int(c)-1
    consts = {k:int(v)-1 for k,v in re.findall(r"tff\((\w+)_definition,axiom,\w+ = 'fmb_\$i_(\d+)'\)", txt)}
    return n, tab, consts
if __name__ == '__main__':
    n, tab, consts = read(sys.argv[1])
    print(n, consts)
    for r in tab: print(' '.join(map(str,r)))
    e = consts.get('e',0)
    rho = [tab[x].index(e) for x in range(n)]
    lam = [[tab[y][x] for y in range(n)].index(e) for x in range(n)]
    sq = [tab[x][x] for x in range(n)]
    print('rho', rho); print('lam', lam); print('sq ', sq); print('lam2', [lam[lam[x]] for x in range(n)])
    comm = all(tab[x][y]==tab[y][x] for x in range(n) for y in range(n))
    assoc = all(tab[tab[x][y]][z]==tab[x][tab[y][z]] for x in range(n) for y in range(n) for z in range(n))
    cip = all(tab[tab[x][y]][rho[x]]==y for x in range(n) for y in range(n))
    ra = all(tab[tab[x][y]][y]==tab[x][tab[y][y]] for x in range(n) for y in range(n))
    la = all(tab[x][tab[x][y]]==tab[tab[x][x]][y] for x in range(n) for y in range(n))
    print('comm',comm,'assoc',assoc,'cip',cip,'RA',ra,'LA',la)

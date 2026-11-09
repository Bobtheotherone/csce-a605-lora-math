from trees import Store, FastModel, GenericModel

st = Store(2)
a, b = st.atoms
mk = st.mk
w = mk(mk(a, a), a)            # <<a,a>,a>  in E(a)
X = mk(a, w)                   # <a,w>
w2 = mk(mk(a, X), X)           # <<a,X>,X>  in E(X)
y = mk(X, mk(X, w2))           # special: <<a,w>,<<a,w>,w2>>
z = X
x = a
for name, fm, gm in [('R3', FastModel(st, True), GenericModel(st, 'R3')),
                     ('none', FastModel(st, False), GenericModel(st, 'none')),
                     ('pasted', FastModel(st, False), GenericModel(st, 'pasted'))]:
    ok, tags, hs = fm.law(x, y, z)
    okg, hsg = gm.law(x, y, z)
    print(name, 'fast ok=', ok, 'tags=', tags, 'generic ok=', okg, 'agree=', hs == hsg,
          'r=', st.show(hs[4]) if st.SZ[hs[4]] < 40 else st.SZ[hs[4]], 'y pairings=', st.SZ[y])

/* CheckGeometric.m    Magma V2.30-1
   Section 9 and the appendix of the paper by Mohammad Sadek.
   The two blocks can also be run separately in the online calculator.
   No input files are required. The first block is an independent check
   of the dimension argument. Only the second is needed for the counts. */

// Block 1. Parallel weight 2 and trivial level over the Hilbert class field.
// Expected dimension 2. At each prime of norm 4 the roots are 1 and -3.
Qx<x>:=PolynomialRing(Rationals());
H<a>:=NumberField(x^4-9*x^2+4);
OH:=Integers(H);
M:=HilbertCuspForms(H,1*OH,[2,2,2,2]);
print Dimension(M);
assert Dimension(M) eq 2;
for p in PrimesUpTo(4,H) do
    assert CharacteristicPolynomial(HeckeOperator(M,p)) eq (x-1)*(x+3);
end for;
print "Dimension and Hecke polynomials verified.";

// Block 2. The thirty marked parameters and the common reconstruction test.
// Here a=(sqrt(13)+sqrt(5))/2 and th is the involution over K.
Qx<x>:=PolynomialRing(Rationals());
H<a>:=NumberField(x^4-9*x^2+4);
OH:=Integers(H);
r:=a-2/a; s:=a+2/a; w:=r*s;
assert r^2 eq 5 and s^2 eq 13 and w eq 2*a^2-9;
th:=hom<H->H|-a>;
D:=2*r+s; P:=(D-1)/2; A:=(w*D-1)/2;
c:=-2*A/P; d:=(A^2-64*(8+w))/P^2;
// The two residual checks for F, at 3 and 61.
g:=GF(9); i:=Sqrt(g!(-1));
assert #EllipticCurve([g|0,2,0,i,0]) eq 12;
g:=GF(61); r0:=g!26; s0:=g!14;
A0:=(r0*s0*(2*r0+s0)-1)/2;
B0:=A0^2-64*(8+r0*s0);
assert [u:u in g|3*u^4-8*A0*u^3+6*B0*u^2-B0^2 eq 0] eq [g!36];
Hx<z>:=PolynomialRing(H);
// Close the initial marking under a two-isogeny and change of marking.
function marks(b)
    L:={H|b}; seen:={H|};
    while L ne seen do
        u:=Rep(L diff seen);
        Include(~seen,u);
        Include(~L,16/u);
        L:=L join {t[1]:t in Roots(z^2+(3+u)*z-1/u)};
    end while;
    return L;
end function;
X:=marks(H!256); Y:=marks(c^2/d-4); Z:={th(t):t in Y};
U:=X join Y join Z;
assert [#X,#Y,#Z,#U] eq [10,10,10,30];
assert X eq {u:u in U|th(u) eq u};
// The two triples of r-values in the proof of Proposition 3.3.
M0:=A^2-64*(8+w);
sg:=hom<H->H|2/a>;
b0:=256*(8+w)/M0;
b1:=256*(8+w)^3;
B:={b0,th(b0),b1};
hyp:={B,{sg(u):u in B}};
assert #hyp eq 2;
// Check even valuation at every odd prime, first testing the norm.
function passes(u,OH)
    t:=Abs(Norm(u));
    t:=t/2^Valuation(t,2);
    if not IsSquare(t) then return false; end if;
    return not exists{h:h in Factorization(u*OH)|IsOdd(Norm(h[1])) and IsOdd(h[2])};
end function;
L:=[16/t:t in U];
// The six counts are unordered triples, square products, zero values,
// exclusions at odd primes, the old quadruples, and the remaining choices.
nf:=0; ns:=0; nz:=0; nr:=0; nex:=0;
old:=[];
for j in [1..30], l in [j..30], m in [l..30] do
    nf+:=1;
    p:=L[j]; q:=L[l]; t:=L[m];
    e1:=p+q+t; e2:=p*q+p*t+q*t; e3:=p*q*t;
    u:=(p+4)*(q+4)*(t+4);
    assert (e1+8)^2-u eq e1^2-4*e2-e3;
    ok,v:=IsSquare(u);
    if not ok then continue; end if;
    assert v ne 0;
    ns+:=1;
    for eps in [1,-1] do
        z0:=16*(8+e1+eps*v)/e3;
        if z0 eq 0 then
            Exclude(~hyp,{p,q,t});
            nz+:=1;
        elif not passes(z0,OH) then
            nr+:=1;
        elif th(p) eq p and th(q) eq q and th(t) eq t then
            assert th(z0) eq z0;
            R:={*4+z0*h:h in [p,q,t]*};
            W:=8+z0*e1-z0^2*e3/16;
            Append(~old,<R,W>);
        else
            assert #{p,q,t} eq 3 and {p,q,t} ne {th(p),th(q),th(t)};
            nex+:=1;
        end if;
    end for;
end for;
assert #hyp eq 0;
for u in [-130+16*w,-130-16*w,(-3+w)/2,(-3-w)/2] do
    b:=4*u^2/(u+2); f:=4*(u-6)^2/(u+2)^2;
    assert <{*u^2,u^2,u^2*},u^3> in old;
    assert <{*b,b,f*},8*u^2*(6-u)/(u+2)^2> in old;
end for;
print nf,ns,nz,nr,#old,nex;
assert [nf,ns,nz,nr,#old,nex] eq [4960,1896,2,3778,8,4];

/* Expected output
2
Dimension and Hecke polynomials verified.
4960 1896 2 3778 8 4
*/

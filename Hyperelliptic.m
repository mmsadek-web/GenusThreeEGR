/* Genus three curves with everywhere good reduction over quadratic fields.
   The four hyperelliptic curves, the five branch values and the surface factor.
   Run the whole file with assertions enabled. No external input is used. */
SetQuitOnError(true);
SetAssertions(1);
SetColumns(0);
Qx<x> := PolynomialRing(Rationals());
H<b> := NumberField(x^4-9*x^2+4);
O := MaximalOrder(H);
r := b-2/b; s := b+2/b;
assert r^2 eq 5 and s^2 eq 13;
th := hom< H -> H | -b >;
function UnitAtAllPlaces(x)
    return IsIntegral(x) and Abs(Norm(x)) eq 1;
end function;
for t in [s,-s] do
    w := r*t; e := 8+w; D := 2*r+t; d := D^2;
    P := (D-1)/2; A := (w*D-1)/2;
    assert d eq 1+4*e and th(D) eq -D;
    assert P+th(P) eq -1 and P*th(P) eq -e;
    assert A+th(A) eq -1 and IsIntegral(A);
    M := A^2-64*e;
    assert M eq 16+e-A and M*th(M) eq e^(-2);
    assert A*(A+1) eq 16+65*e and (2*A+1)^2 eq 65*(1+4*e);
    assert &and[UnitAtAllPlaces(c) : c in [e,P,M]];
    R<X,Y,T> := PolynomialRing(H,3);
    U := X+D*Y; V := X-D*Y;
    C := T^2-X^2+2*d*X*Y-d*Y^2;
    B := (w-1)*T^2-8*e*X*Y;
    assert P*U^2+th(P)*V^2+T^2 eq C;
    assert 2*(A*T^2-P*U^2)-D*B eq (D-1)*C;
    assert (A*T^2-P*U^2)+(th(A)*T^2-th(P)*V^2) eq -C;
    // Pull the branch polynomial back to the line through (1:0:1).
    S<z> := PolynomialRing(H);
    xx := z^2-d; yy := -2*(z+d); tt := xx+z*yy;
    assert tt^2 eq xx^2-2*d*xx*yy+d*yy^2;
    for k in [1,5] do
        f := (d*((w-1)*tt^2-8*e*xx*yy)^2-256*e*tt^4)/k;
        assert Degree(f) eq 8 and Discriminant(f) ne 0;
        assert k*LeadingCoefficient(f) eq -390-58*w;
        assert Genus(HyperellipticCurve(f)) eq 3;
    end for;
    h := (1+r)*(3+t)/4; p := P/h^2; q := e-2*r-t;
    assert UnitAtAllPlaces(h) and UnitAtAllPlaces(p);
    assert A eq p+4*q and IsIntegral(q);
    assert p+th(p) eq -w*e and p*th(p) eq -e;
    // The dyadic model and the two descent maps in Proposition 3.1.
    R4<R0,S0,T0,Z> := PolynomialRing(H,4);
    U0 := (2*R0+T0)/h; V0 := (2*S0+T0)/th(h);
    L := q*T0^2-p*(R0^2+R0*T0);
    L1 := th(q)*T0^2-th(p)*(S0^2+S0*T0);
    assert A*T0^2-P*U0^2 eq 4*L;
    assert th(A)*T0^2-th(P)*V0^2 eq 4*L1;
    cover := Z^2+L*Z+e*T0^4;
    assert (2*Z+L)^2-L^2+4*e*T0^4 eq 4*cover;
    // After conjugation and swapping R0,S0, L becomes L1 = -L on the conic.
    assert (Z+L)^2+L1*(Z+L)+e*T0^4 eq cover+(L+L1)*(Z+L);
    assert Z^2-L1*Z+e*T0^4 eq cover-(L+L1)*Z;
    // Each reduction has p and its conjugate distinct and nonzero.
    for j in Factorization(2*O) do
        I := j[1]; assert Norm(I) eq 4 and j[2] eq 1;
        F,red := ResidueClassField(I);
        l := red(O!p); m := red(O!th(p));
        assert l*m eq 1 and l+m eq 1;
        // At infinity check the conic derivative and the quadratic term.
        for u in F do
            if l*u^2+m eq 0 then assert l*u+m ne 0 and l*u^2 ne 0; end if;
        end for;
    end for;
    // Cross ratios for the distinguished pair and the other three values.
    assert (A+1)^2-64*e eq th(M) and M-th(M) eq -(2*A+1);
    assert 256*e/(M*th(M)) eq 256*e^3 and M ne th(M);
    assert 256*e^3 ne 256*(8-w)^3;
    // Proposition 7.11. The degree-three isogeny to the conjugate of F.
    c := -2*A/P; f0 := M/P^2;
    assert z*((A-P*z)^2-64*e)/P^2 eq z*(z^2+c*z+f0);
    ell := f0-c^2/3; n0 := 2*c^3/27-c*f0/3;
    z0 := (25-27*r-17*t+3*w)/12;
    v := (5+5*r-t-w)/4;
    assert 3*z0^4+6*ell*z0^2+12*n0*z0-ell^2 eq 0;
    assert z0^3+ell*z0+n0 ne 0 and v*th(v) eq -3;
    assert ell-10*(3*z0^2+ell) eq v^4*th(ell);
    assert n0-14*(5*z0^3+3*ell*z0+2*n0) eq v^6*th(n0);
end for;
print "Four squarefree octics of genus three. Both conics and both dyadic primes passed.";
print "The odd-prime unit identities and the geometric invariants passed.";
for data in [<29,11,10,36>,<61,26,14,52>] do
    k0 := GF(data[1]); r0 := k0!data[2]; s0 := k0!data[3];
    assert r0^2 eq 5 and s0^2 eq 13;
    D0 := 2*r0+s0; P0 := (D0-1)/2; A0 := (r0*s0*D0-1)/2;
    c0 := -2*A0/P0; d0 := (A0^2-64*(8+r0*s0))/P0^2;
    F0 := EllipticCurve([k0 | 0,c0,0,d0,0]);
    assert #F0 eq data[4];
end for;
print "The degree-three isogenies, multiplier -3 and point counts 36 and 52 passed.";
// Enumerate the norms without any bound on the height of a unit.
K<w> := QuadraticField(65); e := 8+w;
assert 16^2-4 eq 36*7 and 16^2+4 eq 4*65;
assert not IsSquare(GF(7)!(-1));
for z0 in [w-8,-w-8] do
    assert Norm(z0) eq -1 and Norm(z0+16) eq -1;
end for;
roots := {K|};
for i in [0,4,8] do
    Ds := {Integers() |}; retained := {K|};
    for a,c in [-1,1] do
        m := a*2^i; n := c*2^(8-i); T := n-m-1;
        D := T^2-4*m;
        Include(~Ds,D);
        if IsSquare(K!D) then
            for j in [-1,1] do
                u := (T+j*Sqrt(K!D))/2;
                assert Norm(u) eq m and Norm(u+1) eq n;
                Include(~retained,u);
                Include(~roots,u*(u+1)/16);
            end for;
        end if;
    end for;
    if i eq 4 then
        assert Ds eq {-63,65,1025};
        assert retained eq {K|(-1+w)/2,(-1-w)/2};
    else
        assert Ds eq {64512,65540,66560};
        c0 := (i eq 0) select -129 else 128;
        assert retained eq {K|c0+16*w,c0-16*w};
    end if;
end for;
assert roots eq {K|1,e^3,-e^(-3)};
assert Norm(1+4*e^4) eq 266265 and Norm(1-4/e^2) eq -1015;
assert {v : v in roots | IsSquare((1+4*e*v)/5)} eq {K|1};
print "The norm enumeration leaves only v = 1 after conjugation.";
// Proposition 4.6 and Appendix B. Clear the denominator (c1*c2/e)^2
// in the symmetric equation for the three units.
Q := Rationals();
R2<a0,e0> := PolynomialRing(Q,2);
c1 := a0^2-64*e0; c2 := (a0+1)^2-64*e0;
f1 := a0*(a0+1)-64*e0;
assert c1+c2 eq 2*f1+1 and c1*c2 eq f1^2-64*e0;
assert (c2-c1)^2 eq 1+4*f1+256*e0;
assert (c1+c2+1)^2-4*(c1*c2+c1+c2) eq 256*e0;
assert [255^2+16*n : n in [63,65]] eq [66033,66065];
for y in [-1,1] do
    assert not IsSquare(Q!(4*(1+64*y)));
    assert not IsSquare((Q!(1+256*y))/(16*(1+64*y)));
end for;
// Symmetric functions in the three conjugates r_i of Appendix B.
R3<i1,i2,i3> := PolynomialRing(Q,3);
s1 := i1+i2+i3; s2 := i1*i2+i2*i3+i3*i1; s3 := i1*i2*i3;
pol := s1^4-4*s1^2*s2+8*s1*s3;
assert (i1^2+i2^2+i3^2)^2-4*((i1*i2)^2+(i2*i3)^2+(i3*i1)^2) eq pol;
assert s1*(s1-2*i1)*(s1-2*i2)*(s1-2*i3) eq -pol;
// Galois switches the first two coordinates and fixes the involution.
V := VectorSpace(GF(2),3);
function switch12(a)
    return Parent(a)![a[2],a[1],a[3]];
end function;
Z := {v : v in V | switch12(v) eq v};
B := {v+switch12(v) : v in V};
assert #Z eq 4 and #B eq 2 and (V![0,0,1]) notin B;
print "Two unramified forms for each geometric class. All checks passed.";

/* Expected output
Four squarefree octics of genus three. Both conics and both dyadic primes passed.
The odd-prime unit identities and the geometric invariants passed.
The degree-three isogenies, multiplier -3 and point counts 36 and 52 passed.
The norm enumeration leaves only v = 1 after conjugation.
Two unramified forms for each geometric class. All checks passed.
*/

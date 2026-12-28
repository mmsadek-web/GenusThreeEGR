/*
  Genus three curves with everywhere good reduction over quadratic fields
  Mohammad Sadek
  The plane quartics in Theorems A, B and C. See Hyperelliptic.m for the other four curves.

  Exact computations for the revised manuscript. Run with
      magma -b Quartics.m
  Alternatively paste the whole file at https://magma-maths.org/calc/
  Use a fresh session with assertions enabled. The run stops at the first error.
  Each of the four parts defines its own functions and fields. No input files are read.

  The classifications of Comalada, Setzer and Kagawa are inputs. The tests
  below verify the arithmetic used in the proofs. They do not assume that
  any search by height exhausts the elliptic curves over a number field.
*/

SetQuitOnError(true);
SetAssertions(1);

// PART 1. Polynomial identities in Sections 5, 6 and 8.
SetColumns(0);
F6<A,B,C,Ap,Bp,Cp> := FunctionField(Rationals(),6);
GM := Matrix(F6,3,3,[2*A,Cp,Bp,Cp,2*B,Ap,Bp,Ap,2*C]);
detM := Determinant(GM);
// Proposition 5.1 and the conic in Proposition 6.2.
ADP<xg,yg,zg> := PolynomialRing(F6,3);
GQ := A*xg^4+B*yg^4+C*zg^4+Ap*yg^2*zg^2+Bp*xg^2*zg^2+Cp*xg^2*yg^2;
coord := [xg,yg,zg];
grad := [Derivative(GQ,i) : i in [1..3]];
assert &+[coord[i]*grad[i] : i in [1..3]] eq 4*GQ;
for i in [1..3] do
    assert grad[i] eq 2*coord[i]*(&+[GM[i,j]*coord[j]^2 : j in [1..3]]);
end for;
// The three binary Sylvester determinants in the resultant product.
binRes := [];
for row in [<B,C,Ap>,<A,C,Bp>,<A,B,Cp>] do
    p := 2*row[1]; q := 2*row[2]; t := row[3];
    sm := Matrix(F6,4,4,[p,0,t,0,0,p,0,t,t,0,q,0,0,t,0,q]);
    Append(~binRes,Determinant(sm));
end for;
assert binRes eq [(Ap^2-4*B*C)^2,(Bp^2-4*A*C)^2,(Cp^2-4*A*B)^2];
d27 := -2^13*(2*A)*(2*B)*(2*C)*(&*binRes)*detM^4;
assert d27 eq -2^16*A*B*C*((Ap^2-4*B*C)*(Bp^2-4*A*C)*(Cp^2-4*A*B))^2*detM^4;
// Squared coordinates of the parametrised conic. The middle coordinate
// before squaring is i*(1+t^2), where i^2 = -1.
ADU<tt> := PolynomialRing(Rationals());
xx := (1-tt^2)^2; yy := -(1+tt^2)^2; zz := 4*tt^2;
assert xx+yy+zz eq 0;
assert xx*yy+yy*zz+zz*xx eq -(tt^8+14*tt^4+1);
print "Ciani gradients, binary resultants and conic parametrisation passed.";

// Ciani coefficients and reconstruction in Lemmas 8.1 and 8.2.
U := Cp^2-4*A*B; V := Bp^2-4*A*C; T := Ap^2-4*B*C;
ac := [U*V,U*T,V*T];
beta := [2*Bp*Cp-4*A*Ap,2*Ap*Cp-4*B*Bp,2*Ap*Bp-4*C*Cp];
ds := [beta[i]^2-4*ac[i] : i in [1..3]];
assert ds eq [-8*A*detM,-8*B*detM,-8*C*detM];
pqr := [Ap^2/(B*C),Bp^2/(A*C),Cp^2/(A*B)];
W := Ap*Bp*Cp/(A*B*C);
rr := [ds[i]/ac[i] : i in [1..3]];
lam := (pqr[1]-4)/rr[1];
assert [4+lam*x : x in rr] eq pqr;
e1 := &+rr; e3 := &*rr;
e2 := rr[1]*rr[2]+rr[1]*rr[3]+rr[2]*rr[3];
assert W eq 8+lam*e1-lam^2*e3/16;
assert W^2 eq (&*pqr);
assert e3^2*lam^2/256-e3*(1+e1/8)*lam+e1^2-4*e2-e3 eq 0;
assert (&*[256*ac[i]*ds[i]^2 : i in [1..3]])
       eq 2^24*(A*B*C)^12*lam^18*e3^8;
assert (&*[r+4 : r in rr]) eq ((&*beta)/(U*V*T))^2;

assert lam eq -U*V*T/(8*A*B*C*detM);
assert detM/(A*B*C) eq 8+2*W-2*(&+pqr);
assert (e1+8-lam*e3/16)^2 eq (&*[r+4 : r in rr]);

// Substitute the symmetric form into the resultant factorisation.
Ra<a> := PolynomialRing(Rationals());
assert -2^16*(a^2-4)^6*(8+2*a^3-6*a^2)^4
    eq -2^20*(a-2)^14*(a+1)^4*(a+2)^6;
assert 16*(4*(a-2)*(a+1))^2*(-4*(a-2))^2*(4*(a-2)*(a+2))^2
    eq 2^16*(a-2)^6*(a+1)^2*(a+2)^2;

r1 := 4*(a-2)*(a+1); r2 := -4*(a-2);
assert r1+r2 eq 4*a*(a-2) and r1*r2 eq -16*(a-2)^2*(a+1);
assert r1^2-r1*r2+r2^2 eq 16*(a-2)^2*(a^2+3*a+3);
assert (2*a*(a-2))^2-4*(a^2-4)^2 eq r1*r2;

// Even quartic and its Jacobian. Solve for the leading coefficient.
L4<c,t,x,y> := FunctionField(Rationals(),4);
aa := (y^2-t*x^2-c^2)/x^4;
xx := t+2*c*(y+c)/x^2; yy := 2*c*xx/x;
dd := t^2-4*aa*c^2;
assert yy^2 eq xx*(xx^2-2*t*xx+dd);
assert t-2*c*(y-c)/x^2 eq dd/xx;
assert -2*c*(t-2*c*(y-c)/x^2)/x eq -dd*yy/xx^2;
// The two models at 2, with t an indeterminate (Proposition 6.4).
Pt<t> := FunctionField(Rationals(),1);
Rmodel<X,Y,Z> := PolynomialRing(Pt,3);
L0 := X+Y+Z;
S0 := X^2*Y^2+Y^2*Z^2+Z^2*X^2;
P0 := 2*X*(Y+Z)-Y^2-Y*Z-Z^2;
T0 := (2*X-Y-Z)*Y*Z;
B0 := X^4+Y^4+Z^4;
assert Evaluate(B0+(16*t-2)*S0,[2*X-Y-Z,Y,Z])
       eq 16*(X^4-X^2*P0+X*T0+t*(P0^2-4*X*T0));
newpts := [2*X-L0,2*Y-L0,2*Z-L0];
assert Evaluate(B0+(16*t-1)*S0,newpts)
       eq 16*(S0-X*Y*Z*L0+t*Evaluate(S0,newpts));
assert Determinant(Matrix(Integers(),3,3,[2,-1,-1,0,1,0,0,0,1])) eq 2;
assert Determinant(Matrix(Integers(),3,3,[1,-1,-1,-1,1,-1,-1,-1,1])) eq -4;
assert 20+14*2+6*4+36-27*4 eq 0 and 20+4*4+72-27*4 eq 0;
// The two j-polynomials and the square classes for imaginary fields.
assert 256*(a+1)^3-17^3*a eq (16*a-1)*(16*a^2+49*a-256);
assert 256*(a+1)^3-257^3*a eq (a-256)*(256*a^2+66304*a-1);
assert 49^2+4*16*256 eq 65*17^2;
assert 66304^2+4*256 eq 2^10*65*257^2;
assert 4+16/(1/16) eq 65*2^2 and 4+16/256 eq 65/4^2;
print "Part 1 passed.";

// PART 2. The reduction models and twists of Theorem A(ii).
SetColumns(0);
function NoProjectiveZeros(fs)
    P := Parent(fs[1]);
    for i in [1..3] do
        I := ideal< P | fs cat [P.i - 1] >;
        if not (P!1 in I) then return false; end if;
    end for;
    return true;
end function;

function SmoothPlaneForm(f)
    return NoProjectiveZeros([f] cat [Derivative(f,i) : i in [1..3]]);
end function;

function CoeffValAtLeast(f, pr, n)
    for c in Coefficients(f) do
        if c ne 0 then
            if Valuation(c,pr) lt n then return false; end if;
        end if;
    end for;
    return true;
end function;

function Ciani(a, x, y, z)
    return x^4+y^4+z^4+a*(x^2*y^2+y^2*z^2+z^2*x^2);
end function;

function ChiForm(a, u, x, y, z)
    return u^2*x^4+y^4+z^4+a*(u*x^2*y^2+y^2*z^2+u*z^2*x^2);
end function;

function DForm(a, u, x, y, z)
    return (a+2)*(x^4+u^2*y^4)+(12-2*a)*u*x^2*y^2
           +8*a*(x^2+u*y^2)*z^2+16*z^4;
end function;

// The common smooth special fibre at the primes above 2.
R2<x2,y2,z2> := PolynomialRing(GF(2),3);
Phi2 := x2^4+y2^4+z2^4+x2^2*y2^2+y2^2*z2^2+z2^2*x2^2
        +x2*y2*z2*(x2+y2+z2);
assert SmoothPlaneForm(Phi2);
print "Characteristic 2 special fibre is geometrically smooth.";
// Point counts of Phi over F_2, F_4, F_8 (Lemma 6.3); they determine L(T) = (1-T+2T^2)^3.
counts := [];
for n in [1,2,3] do
    P2n<xn,yn,zn> := ProjectiveSpace(GF(2^n), 2);
    Cn := Curve(P2n, xn^4+yn^4+zn^4+xn^2*yn^2+yn^2*zn^2+zn^2*xn^2+xn*yn*zn*(xn+yn+zn));
    Append(~counts, #Points(Cn));
end for;
assert counts eq [0, 14, 24];
print "Point counts of Phi over F_2, F_4, F_8:", counts;

// The conic and branch divisor for the hyperelliptic fibre at 7.
R7<x7,y7,z7> := PolynomialRing(GF(7),3);
q7 := x7^2+y7^2+z7^2;
s7 := x7^2*y7^2+y7^2*z7^2+z7^2*x7^2;
assert SmoothPlaneForm(q7);
minors := [Derivative(q7,i)*Derivative(s7,j)
           -Derivative(q7,j)*Derivative(s7,i)
           : i,j in [1..3] | i lt j];
assert NoProjectiveZeros([q7,s7] cat minors);
print "Characteristic 7 conic is smooth; its eight branch points are distinct.";

function PlanePoints(k)
    return [[x,y,k!1] : x,y in k] cat [[x,k!1,k!0] : x in k] cat [[k!1,k!0,k!0]];
end function;
branch7 := [p : p in PlanePoints(GF(7)) | Evaluate(q7,p) eq 0 and Evaluate(s7,p) eq 0];
assert #branch7 eq 8 and &and[p[2] ne 0 : p in branch7];
assert {(p[1]/p[2])^2 : p in branch7} eq {GF(7)|2,4};

// The base field and the extension splitting both twists.
Qt<t> := PolynomialRing(Rationals());
K<w> := NumberField(t^2-65);
OK := MaximalOrder(K);
u := (9+w)/2;
assert Discriminant(OK) eq 65;
assert Norm(4*w-33) eq 49 and Norm(8+w) eq -1;
assert ClassNumber(OK) eq 2;

assert IsIrreducible(t^4-9*t^2+4);
H<b> := NumberField(t^4-9*t^2+4);
OH := MaximalOrder(H);
assert (2*b^2-9)^2 eq 65;
emb := hom< K -> H | 2*b^2-9 >;
assert emb(u) eq b^2;
assert ClassNumber(OH) eq 1;
// Lemma 2.3. Check the primes in the Minkowski bound and both generators.
assert 24*65/4^4 eq 195/32 and 195/32 lt 7;
assert {x[1] : x in Factorization(2*OH)} eq {b*OH,(-2/b)*OH};
assert #Factorization(2*OH) eq 2;
assert &and[Norm(x[1]) eq 4 and x[2] eq 1 : x in Factorization(2*OH)];
for p in [3,5] do
    assert &and[Norm(x[1]) ge 9 : x in Factorization(p*OH)];
end for;
// Odd alternating Taylor truncation bounds exp(-6.7/16) from below.
lower := &+[(-67/160)^i/Factorial(i) : i in [0..5]];
assert lower gt 0 and ((64/5)*lower)^2 gt 65;
assert Degree(H) eq 2*Degree(K);
assert Discriminant(OH) eq Discriminant(OK)^2;
// disc(O_H) = disc(O_K)^2 * N(relative discriminant), so the relative discriminant has norm 1
// and H/K is unramified at all finite primes.
print "The quadratic extension H/K is unramified at every finite prime.";

R<X,Y,Z> := PolynomialRing(K,3);
RH<U,V,W> := PolynomialRing(H,3);
Phi := X^4+Y^4+Z^4+X^2*Y^2+Y^2*Z^2+Z^2*X^2+X*Y*Z*(X+Y+Z);
q := X^2+Y^2+Z^2;
s := X^2*Y^2+Y^2*Z^2+Z^2*X^2;
above2 := Factorization(2*OK);
assert #above2 eq 2;

alist := [K | -130+16*w, -130-16*w, (-3+w)/2, (-3-w)/2];
assert &and[a^2+260*a+260 eq 0 : a in alist[1..2]];
assert &and[a^2+3*a-14 eq 0 : a in alist[3..4]];
eps := 8+w;
assert alist[1]+1 eq -1/eps^2 and alist[1]+2 eq 16/eps;
assert alist[1]-2 eq 4*(4*w-33);
assert (alist[3]+1)*(alist[3]+2) eq 16;
assert eps^2-16/eps eq 257;
forms := [R | ];
verified := 0;

for idx in [1..#alist] do
    a := alist[idx];
    F := Ciani(a,X,Y,Z);
    Fc := ChiForm(a,u,X,Y,Z);
    D := DForm(a,u,X,Y,Z);
    forms cat:= [F,Fc,D];
    delta := -2^20*(a-2)^14*(a+1)^4*(a+2)^6;
    norms := [Norm(a+i) : i in [1,2,-2]];
    if idx le 2 then
        assert norms eq [1,-256,784];
    else
        assert norms eq [-16,-16,-4];
    end if;
    assert IsIntegral(a);
    assert (a-2)*(a+1)*(a+2) ne 0;
    printf "\na = %o\n", a;

    // Explicit integral smooth plane-quartic models at both primes over 2.
    for pp in above2 do
        pr := pp[1];
        assert pp[2] eq 1 and Norm(pr) eq 2;
        if Valuation(a+2,pr) eq 4 then
            assert Valuation(delta,pr) eq 72;
            G := (1/16)*Evaluate(F,[2*X-Y-Z,Y,Z]);
        else
            assert Valuation(a+1,pr) eq 4;
            assert Valuation(delta,pr) eq 36;
            G := (1/16)*Evaluate(F,[X-Y-Z,Y-X-Z,Z-X-Y]);
        end if;
        assert CoeffValAtLeast(G,pr,0);
        assert CoeffValAtLeast(G-Phi,pr,1);
    end for;
    print "  Both primes above 2: smooth integral quartic models verified.";

    // Outside the primes dividing (a-2)(a+1)(a+2), the displayed Ciani model is smooth at
    // every odd prime by Proposition 5.1 and Lemma 6.1(i). This is an exhaustive check.
    exceptional := Factorization(((a-2)*(a+1)*(a+2))*OK);
    oddcount := 0;
    for pp in exceptional do
        pr := pp[1];
        if IsEven(Norm(pr)) then continue; end if;
        oddcount +:= 1;
        assert Norm(pr) eq 7;
        assert Valuation(K!7,pr) eq 1;
        assert Valuation(a-2,pr) eq 2;
        assert Valuation(delta,pr) eq 28 and 28 mod 9 eq 1;
        assert Valuation(a+1,pr) eq 0;
        assert Valuation(a+2,pr) eq 0;
        v := (a-2)/49;
        assert Valuation(v,pr) eq 0;
        assert F eq q^2+49*v*s;
        // Smooth proper model in P(1,1,1,2) over the completion at pr:
        // q = 7*T, T^2 + v*s = 0. Its special fibre is the double cover checked above.
        print "  Exceptional prime of norm 7: smooth hyperelliptic model verified.";
    end for;
    if idx le 2 then
        assert oddcount eq 1;
    else
        assert oddcount eq 0;
    end if;
    print "  All remaining odd primes: smooth displayed Ciani model.";

    // Verify both isomorphisms over H, including invertibility.
    ah := emb(a);
    uh := emb(u);
    Fh := Ciani(ah,U,V,W);
    assert Evaluate(Fh,[b*U,V,W]) eq ChiForm(ah,uh,U,V,W);
    assert Evaluate(Fh,[U+b*V,U-b*V,2*W]) eq DForm(ah,uh,U,V,W);
    assert Determinant(Matrix(H,3,3,[b,0,0, 0,1,0, 0,0,1])) ne 0;
    assert Determinant(Matrix(H,3,3,[1,b,0, 1,-b,0, 0,0,2])) ne 0;
    print "  Both twist isomorphisms over H verified.";
    verified +:= 3;
end for;
assert #forms eq 12 and verified eq 12;
// The induced permutations on the four projective sign vectors.
points := [[1,i,j] : i,j in [1,-1]];
permX := Sym(4)![Index(points,[1,-p[2],-p[3]]) : p in points];
permXY := Sym(4)![Index(points,[1,p[2],p[2]*p[3]]) : p in points];
permYZ := Sym(4)![Index(points,[1,p[3],p[2]]) : p in points];
G4 := sub<Sym(4)|permX,permXY,permYZ>;
assert #G4 eq 24 and Order(permX) eq 2 and Order(permXY) eq 2;
assert #[i : i in [1..4] | i^permX eq i] eq 0;
assert #[i : i in [1..4] | i^permXY eq i] eq 2;
assert Sort([cl[2] : cl in Classes(G4) | cl[1] le 2]) eq [1,3,6];

// The rational automorphism groups of the twists in Theorem 7.7.
CX := Centralizer(G4,permX);
CT := Centralizer(G4,permXY);
assert #CX eq 8 and #CT eq 4;
assert Sort([Order(v) : v in CX]) eq [1,2,2,2,2,2,4,4];
assert Sort([Order(v) : v in CT]) eq [1,2,2,2];
print "Orders of rational automorphism groups for C_a, C_a^chi and D_a:",[#G4,#CX,#CT];

// Proposition on the elliptic quotients and the 2-isogeny.
function EllCoeff(a)
    return [-4*a*(a-2),-16*(a-2)^2*(a+1)];
end function;
function Inv46(p,q)
    return [16*(p^2-3*q),-64*p^3+288*p*q];
end function;
for i in [1,3] do
    cc := EllCoeff(alist[i]); dd := EllCoeff(alist[i+1]);
    c1 := Inv46(cc[1],cc[2]); c2 := Inv46(dd[1],dd[2]);
    mu := (i eq 1) select (524+65*w)/7 else (7+w)/4;
    assert c2 eq [mu^4*c1[1],mu^6*c1[2]];
    jj := (i eq 1) select 257^3 else 17^3;
    assert c1[1]^3 eq jj*16*cc[2]^2*(cc[1]^2-4*cc[2]);
end for;
cc := EllCoeff(alist[3]); rr := 72-8*w;
assert rr^2+cc[1]*rr+cc[2] eq 0;
p0 := cc[1]+3*rr; q0 := 3*rr^2+2*rr*cc[1]+cc[2];
assert p0 eq 130-14*w and q0 eq 7296-896*w;
assert -2*p0 eq -260+28*w and p0^2-4*q0 eq 456-56*w;
iv := Inv46(-2*p0,p0^2-4*q0); mu := (23-3*w)/2;
cc := EllCoeff(alist[1]);
assert Inv46(cc[1],cc[2]) eq [mu^4*iv[1],mu^6*iv[2]];

print "The conjugate isomorphisms and the degree-two isogeny in Proposition 7.9 passed.";

// Traces and the point count in Corollary 7.10.
assert counts eq [3-3*1,5-3*(1^2-4),9-3*(1^3-6*1)];
for tr in [-1,1] do
    assert tr^2-4 eq -3;
end for;
assert 5+3*3 eq 14 and 14 gt 2*(4+1);
print "Frobenius traces and the bound for hyperelliptic curves passed.";
print "Part 2 passed.";

// PART 3. Reconstruction for Theorem C and the marked elliptic quotients in Sections 8 and 9.
SetColumns(0);
function JData(K,w,d)
    // Coefficients (A,B) in y^2=x(x^2+Ax+B) from Comalada, Section 5.
    // One can discard twists and include conjugates after computing j.
    // The coefficient columns are used even for entries E33 and E35.
    if d eq 6 then
        e := 5+2*w;
        models := [<-2*(e-1),4*e>,<-14*(e-1),4/e>,<14*(e-1)*e,4*e>];
        expected := [K|8000,188837384000+77092288000*w];
    elif d eq 7 then
        e := 8+3*w;
        models := [<-1-2*e^2,16*e^3>,<2+4*e^2,K!1>,<8*e-1,16*e^2>];
        expected := [K|-15^3,255^3,137458661985000+51954490735875*w];
    elif d eq 14 then
        e := 15+4*w;
        models := [<-3*(e-1)/2,16*e>,<3*(e-1),-e>];
        expected := [K|-15^3,255^3];
    elif d eq 22 then
        e := 197+42*w;
        models := [<-2*(e-1)/7,4*e>];
        expected := [K|8000];
    elif d eq 38 then
        e := 37+6*w;
        models := [<2*(e-1)/3,4*e>];
        expected := [K|8000];
    elif d eq 41 then
        e := 32+5*w;
        models := [<(3*e-1)/2,e*(e-1)/2>,<(e+43)/10,(e+1)/2>,<-2*e^2,e^2>];
        expected := [K|157216+24565*w,132353+20400*w,34382807776+5369692165*w];
    elif d eq 65 then
        e := 8+w;
        models := [<2*e^2-1,16*e^3>,<8*e+1,16*e^2>,
                   <(e+3)/2,(e+1)^2/4>,<-2*(2*e^2-1),K!1>];
        expected := [K|17^3,257^3,7216+833*w,(256*e^2+1/e)^3];
        assert (16-w)^3 eq 7216-833*w;
    elif d eq 77 then
        e := (9+w)/2;
        models := [<3*(e^3-1)/10,16*e^3>,<-3*(e^3-1)/5,-e^3>];
        expected := [K|-15^3,255^3];
    else
        assert d eq 86;
        e := 10405+1122*w;
        models := [<2*(e-1)/51,4*e>];
        expected := [K|8000];
    end if;
    assert Abs(Norm(e)) eq 1;
    js := {K|};
    for ab in models do
        a := ab[1]; b := ab[2];
        s := a^2/b-4;
        j := 256*(s+1)^3/s;
        assert j eq jInvariant(EllipticCurve([K|0,a,0,b,0]));
        Include(~js,j);
        Include(~js,Trace(j)-j);
    end for;
    assert js eq (SequenceToSet(expected) join {K|Trace(z)-z : z in expected});
    return js;
end function;

function EvenAtOddPrimes(lam,OK)
    assert lam ne 0;
    for pe in Factorization(lam*OK) do
        if IsOdd(Norm(pe[1])) and IsOdd(pe[2]) then return false; end if;
    end for;
    return true;
end function;

function CianiInvariants4(A,B,C,Ap,Bp,Cp)
    return <{*Ap^2/(B*C),Bp^2/(A*C),Cp^2/(A*B)*},Ap*Bp*Cp/(A*B*C)>;
end function;

procedure CheckField(d,ns,nq,nzero,ngood)
    K<w> := QuadraticField(d);
    OK := MaximalOrder(K);
    js := JData(K,w,d);
    Pol<S> := PolynomialRing(K);
    sig := {K|};
    for j in js do
        g := 256*(S+1)^3-j*S;
        for root in Roots(g) do
            assert root[2] eq 1;
            Include(~sig,root[1]);
        end for;
    end for;
    assert #sig eq ns;
    assert &and[s ne 0 and s ne -4 : s in sig];
    assert &and[EvenAtOddPrimes(s,OK) : s in sig];
    if d eq 65 then
        e := 8+w;
        assert sig eq {K|1/16,256,(-49+17*w)/32,(-49-17*w)/32,
                        (-2072+257*w)/16,(-2072-257*w)/16,
                        (49+17*w)/32,(49-17*w)/32,256*e^3,-256/e^3};
        rootsByJ := [<17^3,[K|1/16,(-49+17*w)/32,(-49-17*w)/32]>,
                     <257^3,[K|256,(-2072+257*w)/16,(-2072-257*w)/16]>,
                     <7216+833*w,[K|(49+17*w)/32]>,
                     <7216-833*w,[K|(49-17*w)/32]>,
                     <(256*e^2+1/e)^3,[K|256*e^3]>,
                     <(256/e^2-e)^3,[K|-256/e^3]>];
        for row in rootsByJ do
            assert {s : s in sig | 256*(s+1)^3 eq row[1]*s} eq SequenceToSet(row[2]);
        end for;
        for s in [(49+17*w)/32,(49-17*w)/32,256*e^3,-256/e^3] do
            assert not IsSquare((3+s)^2+4/s);
            assert Norm(4+16/s) in {-49/4,-261121/256};
        end for;
    elif d eq 7 then
        e := 8+3*w;
        assert sig eq {K|-1/16,-256,e^3/16,1/(16*e^3),256*e^3,256/e^3};
    elif d eq 6 then
        e := 5+2*w;
        assert sig eq {K|4,4*e^4,4/e^4};
    end if;
    vals := [K|16/s : s in sig];
    triples := 0; count := 0; zeros := 0; good := [];
    for i in [1..ns] do
      for j in [i..ns] do
        for k in [j..ns] do
          triples +:= 1;
          x := vals[i]; y := vals[j]; z := vals[k];
          if d eq 65 then
              assert (z-x-y)^2 ne x*y*(4+z);
          end if;
          ok,sqroot := IsSquare((4+x)*(4+y)*(4+z));
          if not ok then continue; end if;
          e1 := x+y+z; e2 := x*y+y*z+z*x; e3 := x*y*z;
          for sg in [1,-1] do
            count +:= 1;
            lam := 16*(e1+8+sg*sqroot)/e3;
            assert e3^2*lam^2/256-e3*(1+e1/8)*lam+e1^2-4*e2-e3 eq 0;
            P := 4+lam*x; Q := 4+lam*y; R := 4+lam*z;
            W := 8+lam*e1-lam^2*e3/16;
            assert W^2 eq P*Q*R;
            if lam eq 0 then
                zeros +:= 1;
                assert P eq 4 and Q eq 4 and R eq 4 and W eq 8;
                continue;
            end if;
            assert 8+2*W-2*(P+Q+R) eq -lam^2*e3/8;
            assert W ne 0;
            if EvenAtOddPrimes(lam,OK) then
                Append(~good,<{*P,Q,R*},W>);
            end if;
          end for;
        end for;
      end for;
    end for;
    printf "d=%o  roots=%o  triples=%o  choices=%o  zero=%o  odd_rejections=%o  survivors=%o\n",
           d,#sig,triples,count,zeros,count-zeros-#good,#good;
    assert triples eq Binomial(ns+2,3);
    assert count eq nq and zeros eq nzero and #good eq ngood;
    if d eq 65 then
        u := (9+w)/2;
        known := [];
        for a in [K|-130+16*w,-130-16*w,(-3+w)/2,(-3-w)/2] do
            Append(~known,CianiInvariants4(K!1,K!1,K!1,a,a,a));
            Append(~known,CianiInvariants4(a+2,(a+2)*u^2,K!16,8*a*u,8*a,(12-2*a)*u));
        end for;
        assert triples eq 220 and count div 2 eq 92;
        assert #known eq 8;
        for a in [K|-130+16*w,-130-16*w,(-3+w)/2,(-3-w)/2] do
            v1 := 4*a^2/(a+2);
            v2 := 4*(a-6)^2/(a+2)^2;
            assert <{*a^2,a^2,a^2*},a^3> in known;
            assert <{*v1,v1,v2*},8*a^2*(6-a)/(a+2)^2> in known;
        end for;
        for v in known do
            assert #[z : z in known | z eq v] eq 1;
            assert #[z : z in good | z eq v] eq 1;
        end for;
    end if;
end procedure;

CheckField(6,3,0,0,0);
CheckField(7,6,44,0,0);
CheckField(14,2,0,0,0);
CheckField(22,1,0,0,0);
CheckField(38,1,0,0,0);
CheckField(41,10,184,2,0);
CheckField(65,10,184,0,8);
CheckField(77,2,0,0,0);
CheckField(86,1,0,0,0);
print "The eight survivors for d = 65 agree, with multiplicity one, with C_a and D_a.";
print "Part 3 passed.";

// PART 4. Lemma 2.3 and the descent in Section 9.
SetColumns(0);
// The field H and the four unit signatures.
Rt<t> := PolynomialRing(Rationals());
H<z> := NumberField(t^4-9*t^2+4);
b := (1+z-2/z)/2; c := (1+z+2/z)/2;
assert (2*b-1)^2 eq 5 and (2*c-1)^2 eq 13;
eta := b*c-c-2;
assert Evaluate(t^4+9*t^3+20*t^2+7*t-1,eta) eq 0;
assert Norm(eta) eq -1 and Norm(c+1) eq 1 and Norm(b) eq 1;
// Compute signs without floating point approximations. The expressions
// below are bilinear, hence their extrema on these boxes are at corners.
assert 223^2 lt 50000 and 224^2 gt 50000;
assert 360^2 lt 130000 and 361^2 gt 130000;
signs := [];
for i in [1,-1] do
    for j in [1,-1] do
        vals := [(i*x-100)*(100+j*y)-80000 : x in [223,224], y in [360,361]];
        assert Min(vals) gt 0 or Max(vals) lt 0;
        Append(~signs,(Min(vals) gt 0) select 0 else 1);
    end for;
end for;
assert signs eq [1,1,1,0];
assert Rank(Matrix(GF(2),4,4,[1,1,1,1,0,0,1,1,0,1,0,1] cat signs)) eq 4;
assert {i^2 mod 8 : i in [1,3,5,7]} eq {1};
assert 5 mod 8 notin {1,7};
assert {a mod 8 : a in [0..15] | (a^2-65) mod 16 eq 0} eq {1,7};
print "Unit signatures and dyadic square classes passed.";
K<w> := QuadraticField(65);
// The ten parameters in Lemma 8.3.
P<t> := PolynomialRing(K);
e := 8+w;
js := [K|17^3,257^3,7216+833*w,7216-833*w,(256*e^2+1/e)^3,(256/e^2-e)^3];
sig := {K|};
for j in js do
    for v in Roots(256*(t+1)^3-j*t) do Include(~sig,v[1]); end for;
end for;
assert #sig eq 10;

// The four exceptional parameters in Proposition 9.3.
for s0 in [(49+17*w)/32,(49-17*w)/32,256*e^3,-256/e^3] do
    assert s0 in sig;
    expect := (256*(s0+1)^3/s0 in {7216+833*w,7216-833*w})
               select -49/4 else -261121/256;
    assert Norm(4+16/s0) eq expect;
end for;
// The Klein quartic parameter in Lemma 7.4.
Km7<d7> := QuadraticField(-7);
ak := 3*(-1+d7)/2;
pr7 := Factorization(7*MaximalOrder(Km7));
assert #pr7 eq 1 and pr7[1][2] eq 2;
assert [Valuation(ak+j,pr7[1][1]) : j in [-2,1,2]] eq [1,0,0];
print "Four exceptional norms in Proposition 9.3 and Klein valuations [1,0,0] passed.";

// A permutation model of the group in Proposition 9.3.
// AT, AR and AP represent z, r and h respectively.
AS := Sym(4);
AT := AS![2,1,4,3]; AP := AS![2,1,3,4];
AR := AS![3,4,2,1];
assert AR^2 eq AT and AP*AR*AP eq AR^(-1);
AD := sub<AS|AR,AP>;
assert #AD eq 8 and Centralizer(AS,AT) eq AD;

// On the quotient by the central involution in Proposition 9.3,
// normalise the discriminant of the equation in Z^2 to be monic.
AD2<av,bv> := FunctionField(Rationals(),2);
ADT<tx> := PolynomialRing(AD2);
coef := av-bv^2/4;
branch := tx^4+coef*tx^2+1;
assert bv^2*tx^2-4*(tx^4+av*tx^2+1) eq -4*branch;
assert Discriminant(branch) eq 16*(coef^2-4)^2;
assert branch-(2+coef) eq (tx^2-1)*(tx^2+coef+1);
assert branch-(2-coef) eq (tx^2+1)*(tx^2+coef-1);
// The image of a generating pair under an automorphism of AD that
// acts trivially on AD/<AT> has the form (AT^i*AR,AT^j*AP).
swapped := [];
for i,j in [0,1] do
    rot := AT^i*AR; refl := AT^j*AP;
    assert rot^2 eq AT and refl^2 eq (AS!1) and refl*rot*refl eq rot^(-1);
    if refl ne AP and rot*refl ne AR*AP then
        assert rot eq AR and refl eq AT*AP;
        Append(~swapped,<i,j>);
    end if;
end for;
assert swapped eq [<0,1>];
assert AR*AP*AR^(-1) eq AT*AP and AR*(AT*AP)*AR^(-1) eq AP;
print "The dihedral branch polynomial and the action interchanging both pairs passed.";
print "Part 4 passed.";
print "All four parts passed.";

/* Magma Online Calculator
Ciani gradients, binary resultants and conic parametrisation passed.
Part 1 passed.
Characteristic 2 special fibre is geometrically smooth.
Point counts of Phi over F_2, F_4, F_8: [ 0, 14, 24 ]
Characteristic 7 conic is smooth; its eight branch points are distinct.
The quadratic extension H/K is unramified at every finite prime.
a = 16*w - 130
  Both primes above 2: smooth integral quartic models verified.
  Exceptional prime of norm 7: smooth hyperelliptic model verified.
  All remaining odd primes: smooth displayed Ciani model.
  Both twist isomorphisms over H verified.
a = -16*w - 130
  Both primes above 2: smooth integral quartic models verified.
  Exceptional prime of norm 7: smooth hyperelliptic model verified.
  All remaining odd primes: smooth displayed Ciani model.
  Both twist isomorphisms over H verified.
a = 1/2*(w - 3)
  Both primes above 2: smooth integral quartic models verified.
  All remaining odd primes: smooth displayed Ciani model.
  Both twist isomorphisms over H verified.
a = 1/2*(-w - 3)
  Both primes above 2: smooth integral quartic models verified.
  All remaining odd primes: smooth displayed Ciani model.
  Both twist isomorphisms over H verified.
Orders of rational automorphism groups for C_a, C_a^chi and D_a: [ 24, 8, 4 ]
The conjugate isomorphisms and the degree-two isogeny in Proposition 7.9 passed.
Frobenius traces and the bound for hyperelliptic curves passed.
Part 2 passed.
d=6  roots=3  triples=10  choices=0  zero=0  odd_rejections=0  survivors=0
d=7  roots=6  triples=56  choices=44  zero=0  odd_rejections=44  survivors=0
d=14  roots=2  triples=4  choices=0  zero=0  odd_rejections=0  survivors=0
d=22  roots=1  triples=1  choices=0  zero=0  odd_rejections=0  survivors=0
d=38  roots=1  triples=1  choices=0  zero=0  odd_rejections=0  survivors=0
d=41  roots=10  triples=220  choices=184  zero=2  odd_rejections=182  survivors=0
d=65  roots=10  triples=220  choices=184  zero=0  odd_rejections=176  survivors=8
d=77  roots=2  triples=4  choices=0  zero=0  odd_rejections=0  survivors=0
d=86  roots=1  triples=1  choices=0  zero=0  odd_rejections=0  survivors=0
The eight survivors for d = 65 agree, with multiplicity one, with C_a and D_a.
Part 3 passed.
Unit signatures and dyadic square classes passed.
Four exceptional norms in Proposition 9.3 and Klein valuations [1,0,0] passed.
The dihedral branch polynomial and the action interchanging both pairs passed.
Part 4 passed.
All four parts passed.
3.1s · Magma V2.30-1 | 1.53s | 32.09MB | seed 2496471265
*/

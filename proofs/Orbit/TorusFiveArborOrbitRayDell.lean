import TorusFiveArborOrbitRayGladeLift
namespace Torus.Duplex.Dell
open Finset Forest
open scoped Classical
noncomputable section
variable {α β K L:Type} {n m k h d r a b q:ℕ}

structure Mat (K:Type) where
  a:K
  b:K
  c:K
  d:K

variable [CommRing K] {X:Fin h → K×K} {i j:Fin h} {u v w:Word h} {A B:Mat K}

def Mat.one (K:Type) [CommRing K]:Mat K:=⟨1,0,0,1⟩

def Mat.mul (A B:Mat K):Mat K:=
  ⟨A.a*B.a+A.b*B.c,A.a*B.b+A.b*B.d,A.c*B.a+A.d*B.c,A.c*B.b+A.d*B.d⟩

def Mat.det (A:Mat K):K:=A.a*A.d-A.b*A.c

def Mat.tr (A:Mat K):K:=A.a+A.d

def Mat.disc (A:Mat K):K:=A.tr^2-4*A.det

def base (p:K×K):Mat K:=⟨p.1,-p.2,1,-p.1⟩

def prod (X:Fin h → K×K):Word h → Mat K
 | []=>Mat.one K
 | i::w=>(base (X i)).mul (prod X w)

theorem Mat.mul_one (A:Mat K):A.mul (Mat.one K)=A:=by simp [mul,one]

theorem Mat.one_mul (A:Mat K):(Mat.one K).mul A=A:=by simp [mul,one]

theorem Mat.assoc (A B C:Mat K):(A.mul B).mul C=A.mul (B.mul C):=by
  simp only [mul]
  congr 1 <;> ring

theorem Mat.det_mul (A B:Mat K):(A.mul B).det=A.det*B.det:=by
  simp only [mul,det]
  ring

theorem base_det (p:K×K):(base p).det=p.2-p.1^2:=by
  simp only [base,Mat.det]
  ring

theorem base_wrap (p:K×K) (A:Mat K):
    (((base p).mul A).mul (base p)).disc=(base p).det^2*A.disc:=by
  simp only [Mat.disc,Mat.tr,Mat.det_mul]
  have E:(((base p).mul A).mul (base p)).tr= -(base p).det*A.tr:=by
    simp only [Mat.tr,Mat.det,Mat.mul,base]
    ring
  unfold Mat.tr at E
  rw [E]
  ring

theorem prod_mul (X:Fin h → K×K) (u v:Word h):prod X (u++v)=(prod X u).mul (prod X v):=by
  induction u with
  | nil=>simp [prod,Mat.one_mul]
  | cons i u ih=>rw [List.cons_append,prod,prod,ih,Mat.assoc]

theorem prod_one (X:Fin h → K×K) (i:Fin h):prod X [i]=base (X i):=by
  rw [prod,prod,Mat.mul_one]

end
end Torus.Duplex.Dell

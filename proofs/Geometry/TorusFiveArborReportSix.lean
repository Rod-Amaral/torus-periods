import TorusFiveArborShortList
import TorusFiveArborRejects
import TorusFiveArborSheet
import TorusFiveArborShow
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def matrix6 : List Vec :=
   threeOrders 12 3 ++ sixOrders 0 12 15 ++ sixOrders 0 13 14 ++ sixOrders 0 9 18 ++
   sixOrders 3 6 18 ++ sixOrders 3 10 14 ++ sixOrders 4 10 13

def report6 (g m:ℕ) (f:K→ℕ) (R:K→Vec):Prop:=
   if g=133 then ∃u:K,f u=15 ∧ R u=(79,719,719)
   else if m=34 then ∀u:K,f u≤15
   else encode f∈matrix6 ∧ ∀u:K,10≤f u → R u∈shapes6 (f u)

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192

instance (g m:ℕ) (f:K→ℕ) (R:K→Vec):Decidable (report6 g m f R):=by
  unfold report6;infer_instance

def certify6 (g x y m:ℕ):Prop :=
  let v:=digits6 g
  ∀a∈Wing.available v.1,∀b∈Wing.available v.2.1,∀c∈Wing.available v.2.2,
    fitsRow (trio a b c) x y m id →
    report6 g m (span (loadMap (trio a b c))) (profileOf (trio a b c) x y)
instance (g x y m:ℕ):Decidable (certify6 g x y m):=by unfold certify6;dsimp only;infer_instance

theorem central6 : certify6 666 9 9 30:=by decide +kernel
theorem side6 : certify6 666 5 9 34:=by decide +kernel
theorem otherSide6 : certify6 666 9 5 34:=by decide +kernel
theorem tiny6 : certify6 133 9 9 30:=by decide +kernel

theorem record6 {R:K→ℕ} {m g:ℕ} (H:LegalRows R M)
    (E:classOf R=g) (W:fitsRow M x y m id)
    (Q:certify6 g x y m) (S:certify6 g y x m):
    report6 g m (span (loadMap M)) (profileOf M x y):=by
  have P {i:K} {a:ℕ} (U:R i=a):encode (M i)∈Wing.available a:=by
    subst a;exact Wing.contains (H i)
  obtain ⟨i,U,⟨V,Z⟩|⟨V,Z⟩⟩:=arrangementOf.order R _ ((listed6 H).trans (congrArg digits6 E))
  · have D:=Q _ (P U) _ (P V) _ (P Z)
    rw [in_order] at D
    have T:=D (W.rotate i)
    rw [show span (loadMap (shiftRows M i))=span (loadMap M) from funext (span_shift (loadMap M) i),
        show profileOf (shiftRows M i) x y=profileOf M x y from funext fun u=>profileRotate M x y u i] at T
    exact T
  have D:=S _ (P U) _ (P V) _ (P Z)
  rw [reverse_order] at D
  have T:=D (W.invert i)
  rw [show span (loadMap (reverseRows M i))=span (loadMap M) from funext (spanInvert M i),
      show profileOf (reverseRows M i) y x=profileOf M x y from funext fun u=>profileInvert M x y u i] at T
  exact T

def local6 (z:ℕ→ℤ) (C:Policy 3) (q:ℤ) (h:K) :=
    profileOf (layout z C h q 1) (avail z C h q 2 1) (avail z C h q 2 2)

theorem Ordinary.report {g s t m:ℕ} (H:Ordinary z B C p x y)
    (K0:kind6 (design6 z p x y) h u g s t m) (Q:certify6 g s t m) (S:certify6 g t s m):
    report6 g m (sheet z (augment p 2 u) h) (local6 z C (augment p 2 u) h):=by
  obtain ⟨G,X,Y,T⟩:=K0
  have E:=H.price h u
  dsimp only at E
  rw [X,Y,T] at E
  have W:=record6 (H.rows h u) G E Q S
  rw [formSheet] at W
  have F (r:K) (V:r≠0):avail z C h (augment p 2 u) 2 r=9-beam (pop6 (design6 z p x y)) h u r:=by
    unfold avail
    rw [H.fixed _ le_rfl,H.two _ V,H.far]
    omega
  unfold local6
  rw [F _ (by decide),F _ (by decide),X,Y]
  exact W

#print axioms Ordinary.report
#print axioms central6
#print axioms side6
#print axioms otherSide6
#print axioms tiny6

end Torus.Pencil.Fuse.Arbor

import TorusFiveArborRayCriterion
import TorusFiveArborMajority729
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

namespace Local
open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
variable {x y:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {σ₀:Fin (p^a)→Fin (p^k)}

def count (p a k d:ℕ) (z:ℕ→ℤ) (x:ℕ) (b:ℤ):ℕ:=
  ((univ:Finset (Fin (p^k))).filter
    (fun u=>z (x+p^a*u.val)≡b [ZMOD (p:ℤ)^(a+d)])).card

/-- At the slope of this pair, the two sets of matching values
together require more positions than a projected line has lifts. -/
def Safe (p a k d:ℕ) (z w:ℕ→ℤ) (x y:ℕ):Prop:=
  ∃h≤d,Fast p a (h+1) w x y ∧
    p^k<count p a k h z x (w x)+count p a k h z y (w y)

structure Check (p a k d:ℕ) (z w:ℕ→ℤ):Prop where
  short:Short p a (d+1) w
  get:∀x<p^a,∃u<p^(a+k),x≡u [MOD p^a] ∧ w x=z u
  edge:∀x<p^a,∀y<p^a,x≠y → x≡y [MOD p] → Safe p a k d z w x y
  tri:∀x<p^a,∀y<p^a,∀l<p^a,x≠y → x≠l → y≠l →
    Safe p a k d z w x y ∨ Safe p a k d z w y l ∨ Safe p a k d z w l x

omit [Fact p.Prime] in
theorem copyCount (t:Fin (p^k)) (x:Fin (p^a)):
    count p a k d z x.val (z (index x t))≤
      (copies p a (d+1) (points z x t) (points z x : Fin (p^k)→Point)).card:=by
  apply card_le_card
  intro u U
  have K:z (index x u)≡z (index x t) [ZMOD (p:ℤ)^(a+d)]:=(mem_filter.mp U).2
  have P:Copy p a (d+1) (points z x t) (points z x u):=by
    refine ⟨(level x t).symm.trans (level x u),?_⟩
    rw [←add_assoc,pow_succ']
    exact K.symm.mul_left'
  exact mem_filter.mpr ⟨mem_univ _,P⟩

theorem Safe.good (M:∀i:Fin (p^a),w i.val=z (index i (σ₀ i))) (N:x≠y)
    (Q:Safe p a k d z w x.val y.val):
    Protected p a k (d+1) (points (k:=k) z) (row z σ₀) x y:=by
  obtain ⟨h,J,G,T⟩:=Q
  rw [M x,M y] at T
  exact .inr ⟨h+1,by omega,matchGap ((fast N).mpr G) M,T.trans_le
    (Nat.add_le_add (copyCount _ _) (copyCount _ _))⟩

#print axioms Safe.good

end Local

end Rays

end Majority

end Pivot

end Torus.Compression

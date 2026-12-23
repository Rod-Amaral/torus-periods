import TorusFiveArborMajorityProject
import TorusFiveArborPivotApply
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

namespace Samples
open Torus.Compression.Pivot.Rows
variable {x y:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {σ₀:Fin (p^a)→Fin (p^k)}

def values (p a k D:ℕ) (z:ℕ→ℤ) (x:ℕ) (b:ℤ):Finset (Fin (p^k)):=
  univ.filter (fun t=>z (x+p^a*t.val)≡b [ZMOD (p:ℤ)^(a+k-1+D)])

def Enough (p a k D:ℕ) (z w:ℕ→ℤ):Prop:=
  ∀x<p^a,∀y<p^a,x≠y →
    p^k<(values p a k D z x (w x)).card+(values p a k D z y (w y)).card

theorem member {b:ZMod (p^k)} (X:(q u).1≡B.1+(p:ℤ)^a*b.val [ZMOD (p:ℤ)^(a+k)])
    (Y:(q u).2≡B.2 [ZMOD (p:ℤ)^(a+k+D)]):b∈slots p a k D B q:=
  mem_filter.mpr ⟨mem_univ _,u,X,Y⟩

theorem offset (t:Fin (p^k)) (x:Fin (p^a)):
    (values p a k D z x.val (z (index x t))).card≤
      (slots p a k D (points z x t) (points z x : Fin (p^k)→Point)).card:=by
  let f:Fin (p^k)→ZMod (p^k):=fun u=>u.val-(t.val:ZMod (p^k))
  have J:Function.Injective f:=by
    intro u v H
    have B:(u.val:ZMod (p^k))=v.val:=sub_left_inj.mp H
    exact Fin.ext ((ZMod.natCast_eq_natCast_iff ..).mp B |>.eq_of_lt_of_lt u.isLt v.isLt)
  rw [←card_image_of_injective _ J]
  apply card_le_card
  intro b H
  obtain ⟨u,Q,rfl⟩:=mem_image.mp H
  apply member (u:=u)
  · have K:(u.val:ℤ)≡t.val+((f u).val:ℤ) [ZMOD (p:ℤ)^k]:=by
      rw [←Int.natCast_pow,←ZMod.intCast_eq_intCast_iff]
      simp [f]
    simp only [points,Tree.pt,index,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,
      add_assoc,pow_add _ a k]
    have L:(p:ℤ)^a*u.val≡(p:ℤ)^a*(t.val+((f u).val:ℤ)) [ZMOD (p:ℤ)^a*p^k]:=K.mul_left'
    simpa only [mul_add] using L.add_left (x.val:ℤ)
  have V:z (index x u)≡z (index x t) [ZMOD (p:ℤ)^(a+k-1+D)]:=(mem_filter.mp Q).2
  change (p:ℤ)*z (index x u)≡p*z (index x t) [ZMOD (p:ℤ)^(a+k+D)]
  by_cases K:a+k=0
  · simp [K] at V ⊢
    exact V.mul_left _
  rw [show a+k+D=a+k-1+D+1 by omega,pow_succ']
  exact V.mul_left'

#print axioms offset

end Samples

end Majority

end Pivot

end Torus.Compression

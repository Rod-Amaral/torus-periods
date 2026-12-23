import TorusFiveArborRayLine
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

def Copy (p a d:ℕ) (B C:Point):Prop:=
  B.1≡C.1 [ZMOD (p:ℤ)^a] ∧ B.2≡C.2 [ZMOD (p:ℤ)^(a+d)]

def Partner (p a d:ℕ) (A B C:Point):Prop:=
  Tie p A B C ∧ Line (p^a) (p^(a+d)) A B C

omit [Fact p.Prime] in
theorem Partner.replace (G:Gap p a d A B) (L:Partner p a d A B C) (P:Copy p a d C C₁):
    Partner p a d A B C₁:=by
  obtain ⟨⟨F,Q⟩,J⟩:=L
  obtain ⟨X,Y⟩:=P
  constructor
  · constructor
    · intro h T
      have K:h≤a+d:=le_of_not_gt (fun M=>G.heights (Int.modEq_iff_dvd.mpr
        ((pow_dvd_pow _ M.le).trans T)))
      exact ((Y.sub_right A.2).of_dvd (pow_dvd_pow _ K)).dvd_iff.mp (F h T)
    intro h T
    have H:=(Y.sub_right A.2).dvd_iff
    have K:h≤a+d:=le_of_not_gt (fun M=>G.heights (Int.modEq_iff_dvd.mpr
      (Q _ (H.mpr ((pow_dvd_pow _ M.le).trans T)))))
    exact Q h (((Y.sub_right A.2).of_dvd (pow_dvd_pow _ K)).dvd_iff.mpr T)
  exact line_congr (Int.ModEq.refl _) (Int.ModEq.refl _) (Int.ModEq.refl _)
    (Int.ModEq.refl _) (by rwa [Int.natCast_pow]) (by rwa [Int.natCast_pow]) J

omit [Fact p.Prime] in
theorem here (A B:Point) (p a d:ℕ):Partner p a d A B B:=
  ⟨⟨fun _ h=>h,fun _ h=>h⟩,1,1,B.1-A.1,B.2-A.2,by simp,by simp,by simp,by simp⟩

theorem capacity (co:(r*s).Coprime p)
    (H:Cap (r*p^(a+k)) (s*p^n) F) (G:Gap p a d (F i) B)
    (U:∀j∈M,i≠j) (R:∀j∈M,∀l∈M,j≠l → Line r s (F i) (F j) (F l))
    (W:∀j∈M,Partner p a d (F i) B (F j)):M.card≤p^k:=by
  have P (j:M):∃θ:ZMod (p^k),Ray p a k n (F i) B (F j) θ:=
    through G (W _ j.property).1 (W _ j.property).2 k n
  choose t T using P
  have I:Function.Injective t:=by
    intro j l E
    by_contra N
    have D:j.val≠l.val:=fun V=>N (Subtype.ext V)
    apply H _ _ _ (U _ j.property) (U _ l.property) D
    apply (Torus.split ((co.pow_right (a+k)).mul_right (co.pow_right n)) _ _ _).mpr
    exact ⟨R _ j.property _ l.property D,(T j).line (by rw [E];exact T l)⟩
  simpa only [Fintype.card_coe,ZMod.card] using Fintype.card_le_of_injective t I

#print axioms capacity

end Rays

end Majority

end Pivot

end Torus.Compression

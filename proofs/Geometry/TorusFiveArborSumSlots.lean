import TorusFiveArborSumApply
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

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

theorem slot_info {t:ZMod (p^k)} (H:t∈slots p a k d B q):
    ∃v,(q v).1≡B.1+(p:ℤ)^a*t.val [ZMOD (p:ℤ)^(a+k)] ∧
      (q v).2≡B.2 [ZMOD (p:ℤ)^(a+k+d)]:=(mem_filter.mp H).2

variable [Fintype κ]

theorem many (T:Finset (ZMod (p^k)))
    (H:∀t∈T,∃v,(q v).1≡B.1+(p:ℤ)^a*t.val [ZMOD (p:ℤ)^(a+k)] ∧
      (q v).2≡B.2 [ZMOD (p:ℤ)^(a+d)]):
    T.card≤(copies p a d B q).card:=by
  have K (x:T):∃v:copies p a d B q,(q v.val).1≡B.1+(p:ℤ)^a*x.val.val [ZMOD (p:ℤ)^(a+k)]:=by
    obtain ⟨v,V,W⟩:=H _ x.property
    have X:(q v).1≡B.1 [ZMOD (p:ℤ)^a]:=by
      apply (V.of_dvd (pow_dvd_pow _ (Nat.le_add_right a k))).trans
      simp
    exact ⟨⟨v,mem_filter.mpr ⟨mem_univ _,X.symm,W.symm⟩⟩,V⟩
  choose v V using K
  have P:Function.Injective v:=by
    intro x y E
    have W:=(V x).symm.trans (by rw [E];exact V y :
      (q (v x).val).1≡B.1+(p:ℤ)^a*y.val.val [ZMOD (p:ℤ)^(a+k)])
    have D:=Int.modEq_iff_dvd.mp W
    rw [add_sub_add_left_eq_sub,←mul_sub,pow_add,
      Int.mul_dvd_mul_iff_left (pow_ne_zero _ (Int.natCast_ne_zero.mpr (prime p).ne_zero))] at D
    apply Subtype.ext
    have J:=Int.modEq_iff_dvd.mpr D
    rw [←Int.natCast_pow,←ZMod.intCast_eq_intCast_iff] at J
    simpa using J
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective v P

theorem slots_le (B:Point) (q:κ→Point) (p a k d:ℕ) [Fact p.Prime]:
    (slots p a k d B q).card≤(copies p a d B q).card:=by
  apply many
  intro t H
  obtain ⟨v,V,W⟩:=slot_info H
  exact ⟨v,V,W.of_dvd (pow_dvd_pow _ (by omega:a+d≤a+k+d))⟩

theorem groupCount (G:Group p a (a+k) d q) (hk:0<k) (u:κ):
    p^k≤(copies p a d (q u) q).card:=by
  rw [←ZMod.card (p^k),←card_univ]
  apply many
  intro t _
  obtain ⟨v,V⟩:=G.covers u ((q u).1+(p:ℤ)^a*t.val) (by simp)
  exact ⟨v,V,(G.stable _ _ a le_rfl (by omega) (G.same v u)).of_dvd
    (pow_dvd_pow _ (Nat.le_succ _))⟩

theorem pair_iff (hk:0<k):
    Protected p a k D f (fun i=>f i (σ i)) i j ↔
      ∃d≤D,Gap p a d (f i (σ i)) (f j (σ j)) ∧ p^k<
        (copies p a d (f i (σ i)) (f i)).card+(copies p a d (f j (σ j)) (f j)).card:=by
  refine ⟨?_,Or.inr⟩
  rintro (⟨d,U,G,P⟩|P)
  · refine ⟨d,U,G,?_⟩
    have H (i:ι):0<(copies p a d (f i (σ i)) (f i)).card:=
      card_pos.mpr ⟨σ i,mem_filter.mpr ⟨mem_univ _,Int.ModEq.refl _,Int.ModEq.refl _⟩⟩
    rcases P with A|B|C
    · have:=groupCount A hk (σ i)
      have:=H j
      omega
    · have:=groupCount B hk (σ j)
      have:=H i
      omega
    exact C.trans_le (Nat.add_le_add (slots_le _ _ _ _ _ _) (slots_le _ _ _ _ _ _))
  exact P

#print axioms pair_iff
#print axioms slots_le
#print axioms groupCount

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression

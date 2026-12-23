import TorusFiveArborSwapSingle
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

omit [Fact p.Prime] in
theorem single_tilt (q:ZMod p):Single p a d (translate p d q z) ↔ Single p a d z:=by
  constructor
  · intro H i X j Y I V R S U F
    have B:=H _ X _ Y I (bundle_tilt q V) _ _ (outer_tilt q U) (outer_tilt q F)
    simpa only [sub_add_cancel] using B.add (Int.ModEq.refl (q.val:ℤ))
  intro H i X j Y I V R S U F
  have B:=H _ X _ Y I (bundle_back V) _ _ (outer_back U) (outer_back F)
  simpa only [add_sub_cancel_right] using B.sub (Int.ModEq.refl (q.val:ℤ))

omit [Fact p.Prime] in
theorem small_tilt (q:ZMod p):Small p a d (translate p d q z) ↔ Small p a d z:=by
  constructor
  · exact fun H _ X _ Y _ T I J V W=>H _ X _ Y _ T I J (bundle_tilt q V) (bundle_tilt q W)
  exact fun H _ X _ Y _ T I J V W=>H _ X _ Y _ T I J (bundle_back V) (bundle_back W)

def Omits (p a d:ℕ) (z:ℕ→ℤ) (q:ZMod p):Prop:=
  ∀i<p^(a+1),∀S:ℤ,Outer p a d z i S → ¬S≡q.val [ZMOD (p:ℤ)]

theorem apart_iff (q:ZMod p):
    Apart p a d (translate p d q z) ↔ Omits p a d z q:=by
  constructor
  · intro B i X S L V
    apply (outer_tilt q L).nz B X
    rw [←neg_sub]
    exact dvd_neg.mpr (Int.modEq_iff_dvd.mp V)
  intro B i X j Y e E G H
  have N:¬Same p a i j:=fun A=>G.2 ((pow_dvd_pow _ E).trans A)
  obtain ⟨S,P⟩:=solve (z:=translate p d q z) (d:=d+1) G H (a+d)
  have V:Outer p a d (translate p d q z) i (p*S):=by
    refine ⟨_,Y,N,?_⟩
    rwa [Meet,←mul_assoc ((p:ℤ)^d) p S,←pow_succ]
  apply B _ X _ (outer_back V)
  rw [Int.modEq_iff_dvd,←neg_sub,add_sub_cancel_right]
  exact dvd_neg.mpr (dvd_mul_right _ _)

theorem decide_at (D:0<d) (H:Feasible 3 (a+1) (a+1+(d+1)) z) (q:ZMod 3):
    Possible 3 a d (translate 3 d q z) ↔ Omits 3 a d z q ∧ Small 3 a d z ∧ Single 3 a d z:=by
  rw [←Nat.add_assoc] at H
  have N:=Torus.Chain.shear (a:=a+1) (d:=d) H q
  rw [Nat.add_assoc (a+1) d 1] at N
  rw [law D N,apart_iff,small_tilt,single_tilt]

theorem any_slope (D:0<d) (H:Feasible 3 (a+1) (a+1+(d+1)) z):
    (∃q,Possible 3 a d (translate 3 d q z)) ↔
      Small 3 a d z ∧ Single 3 a d z ∧ ∃q,Omits 3 a d z q:=by
  simp_rw [decide_at D H]
  constructor
  · rintro ⟨q,V,A,B⟩
    exact ⟨A,B,q,V⟩
  rintro ⟨A,B,q,V⟩
  exact ⟨q,V,A,B⟩

end Switch

end Torus.Compression.Repair.Prune

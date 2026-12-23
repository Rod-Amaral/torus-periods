import TorusFiveArborSwapBundle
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

noncomputable def mate (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ):ℕ:=
  if H:∃y<p^(a+1),Twin p a d z x y then H.choose else x

noncomputable def tilt (p a d:ℕ) (z:ℕ→ℤ) (x y:ℕ):ℤ:=
  if H:∃R,OpenPair p a d z (min x y) (max x y) R then H.choose else 1

omit [Fact p.Prime] in
theorem tilt_swap (x y:ℕ):tilt p a d z y x=tilt p a d z x y:=by
  simp only [tilt,min_comm y x,max_comm y x]

omit [Fact p.Prime] in
theorem Can.direction (H:Can p a d z) (X:x<p^(a+1)) (Y:y<p^(a+1))
    (E:Twin p a d z x y):OpenPair p a d z x y (tilt p a d z x y):=by
  have K {x y:ℕ} (X:x<p^(a+1)) (Y:y<p^(a+1)) (E:Twin p a d z x y) (B:x≤y):
      OpenPair p a d z x y (tilt p a d z x y):=by
    have R:=H _ X _ Y E
    simp only [tilt,min_eq_left B,max_eq_right B,dite_eq_left R]
    exact R.choose_spec
  rcases le_total x y with T|T
  · exact K X Y E T
  rw [tilt_swap]
  obtain ⟨A,B,C⟩:=K Y X E.symm T
  exact ⟨A,C,B⟩

omit [Fact p.Prime] in
theorem partner (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ):
    mate p a d z x=x ∨ mate p a d z x<p^(a+1) ∧ Twin p a d z x (mate p a d z x):=by
  unfold mate
  split
  next H=>exact .inr H.choose_spec
  exact .inl rfl

omit [Fact p.Prime] in
theorem Small.pair (Q:Small p a d z) (X:x<p^(a+1)) (Y:y<p^(a+1))
    (E:Twin p a d z x y):mate p a d z x=y:=by
  have H:∃j<p^(a+1),Twin p a d z x j:=⟨_,Y,E⟩
  rw [mate,dite_eq_left H]
  obtain ⟨I,K⟩:=H.choose_spec
  exact Q _ X _ I _ Y K.1 E.1 K.bundle E.bundle

omit [Fact p.Prime] in
theorem partner_lt (X:x<p^(a+1)):mate p a d z x<p^(a+1):=by
  rcases partner p a d z x with E|⟨I,_⟩
  · rwa [E]
  exact I

omit [Fact p.Prime] in
theorem Small.inv (Q:Small p a d z) (X:x<p^(a+1)):
    mate p a d z (mate p a d z x)=x:=by
  rcases partner p a d z x with E|⟨I,T⟩
  · rw [E,E]
  exact Q.pair I X T.symm

omit [Fact p.Prime] in
theorem Small.ne (Q:Small p a d z) (X:x<p^(a+1)) (Y:y<p^(a+1)) (I:x≠y):
    mate p a d z x≠mate p a d z y:=fun K=>I (by rw [←Q.inv X,K,Q.inv Y])

noncomputable def change (p a d:ℕ) (z:ℕ→ℤ) (x:ℕ):ℤ:=
  let i:=x%p^(a+1)
  let j:=mate p a d z i
  z j-(p:ℤ)^d*tilt p a d z i j*((j:ℤ)-i)

omit [Fact p.Prime] in
theorem changed (X:x<p^(a+1)):
    change p a d z x=z (mate p a d z x)-(p:ℤ)^d*tilt p a d z x (mate p a d z x)*
      ((mate p a d z x:ℤ)-x):=by
  simp only [change,Nat.mod_eq_of_lt X]

omit [Fact p.Prime] in
theorem low (p a d:ℕ) (z:ℕ→ℤ):Low p a d z (change p a d z):=by
  intro i X
  rw [changed X]
  rcases partner p a d z i with E|⟨_,T⟩
  · simp [E]
  have V:=T.bundle.meet (tilt p a d z i (mate p a d z i))
  rw [Int.modEq_iff_dvd,show ∀a b c:ℤ,a-(b-c)=c-(b-a) by intros;ring]
  exact Int.modEq_iff_dvd.mp V

end Switch

end Torus.Compression.Repair.Prune

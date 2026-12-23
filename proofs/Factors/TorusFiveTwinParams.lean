import TorusFiveTwinScene
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable (T : Twin q p f)
open Torus.Mirror

structure Frame (T : Twin q p f) where
  a : P
  b : P
  ne : a≠b
  out : T.S.out={a,b}
  m : P
  n : P
  c : Q → P
  nz : ∀ x, c x≠0
  eq : ∀ x r, T.Z x r=m*r+n+c x*(r-a)*(r-b)

theorem Twin.frame : Nonempty (Frame T) := by
  obtain ⟨a,b,ne,ab⟩ := card_eq_two.mp T.count.2.1
  have ha : a∈T.S.out := by simp [ab]
  have hb : b∈T.S.out := by simp [ab]
  choose k d e nz h using T.Zquad
  let m := (T.Z 0 b-T.Z 0 a)/(b-a)
  let n := T.Z 0 a-m*a
  have A : m*a+n=T.Z 0 a := by unfold n;ring
  have B : m*b+n=T.Z 0 b := by
    have div : m*(b-a)=T.Z 0 b-T.Z 0 a := div_mul_cancel₀ _ (sub_ne_zero.mpr ne.symm)
    linear_combination A+div
  refine ⟨⟨a,b,ne,ab,m,n,k,nz,?_⟩⟩
  intro x r
  have i : k x*a^2+d x*a+e x=m*a+n := (h x a).symm.trans ((T.constant ha x).trans A.symm)
  have j : k x*b^2+d x*b+e x=m*b+n := (h x b).symm.trans ((T.constant hb x).trans B.symm)
  rw [h]
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination (r-b)*i+(a-r)*j

variable {T} (F : Frame T)

omit [Fact q.Prime] in
theorem Frame.inside (r : P) : r∈T.S.main ↔ r≠F.a ∧ r≠F.b := by
  have one : r∈T.S.main ↔ r∉T.S.out := by simp [Sheet.main,Sheet.out]
  simp [one,F.out]

theorem Frame.injective : Function.Injective F.c := by
  obtain ⟨r,hr⟩ := card_pos.mp (show 0<T.S.main.card by rw [T.count.1];exact (Tree.prime q).pos)
  intro x y he
  exact T.uniqueZ hr (by rw [F.eq,F.eq,he])

theorem Frame.missing : ∃ t:P, t≠0 ∧ ∀ x, F.c x≠t := by
  have size : (univ.image F.c).card<(univ.erase (0:P)).card := by
    rw [card_image_of_injective _ F.injective,card_univ,ZMod.card,
      card_erase_of_mem (mem_univ _),card_univ,ZMod.card,T.twin]
    omega
  obtain ⟨t,ht,hn⟩ := exists_mem_notMem_of_card_lt_card size
  exact ⟨t,(mem_erase.mp ht).1,fun i e => hn (mem_image.mpr ⟨_,mem_univ i,e⟩)⟩

#print axioms Twin.frame
#print axioms Frame.missing
end Torus.Strips

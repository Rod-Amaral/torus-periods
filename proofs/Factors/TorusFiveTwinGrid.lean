import TorusFiveMirrorTwice
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {u : ZMod q} {z : ZMod p} {V : Finset I}

theorem Family.tight (a : Family f V u z) (h : Grid q p f) (large : 43≤q)
    (twin : p=q+2) (big : (q-2)*p ≤ V.card) :
    V.card ≤ (V.image (fun i => cell q (f i))).card + 7 := by
  have b := a.few_holes h (by omega) big
  have few : (holes p f V).card ≤ 7*p := by
    have d : (q-2)*p + 4*p=p*p := by rw [←add_mul,show q-2+4=p by omega]
    omega
  have hi := a.sparse_image h
  by_contra! e
  have k := missing_bound (p:=p) (V:=V) (f:=f) (k:=8) (by omega)
  omega

variable (S : Sheet q p f)
def Sheet.main := univ.filter (fun x => S.tag x=S.z)
noncomputable def Sheet.indices :=
   (S.main ×ˢ (univ : Finset P)).image (fun i => S.key i.1 i.2)

omit [Fintype I] in
theorem Sheet.count_indices : S.indices.card=S.main.card*p := by
  rw [Sheet.indices,card_image_of_injective _ S.inj,card_product,card_univ,ZMod.card]

omit [Fintype I] in
theorem Sheet.family : Family f S.indices S.u S.z := by
  intro i hi
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
  exact ⟨S.y _ _,(S.val _ _).trans (mem_filter.mp (mem_product.mp hw).1).2⟩

omit [Fintype I] [Fact p.Prime] in
theorem Sheet.count_main : S.main.card+S.out.card=q :=
  (card_filter_add_card_filter_not (s:=univ) (fun i => S.tag i=S.z)).trans
    (by rw [card_univ,ZMod.card])

omit [Fintype I] in
theorem Sheet.projection :
    (S.indices.image (fun i => cell q (f i))).card ≤ S.main.card*q := by
  have sub : S.indices.image (fun i => cell q (f i)) ⊆ S.main ×ˢ (univ : Finset Q) := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact mem_product.mpr ⟨by
      simp only [cell,S.x]
      exact (mem_product.mp hk).1,mem_univ _⟩
  have le := card_le_card sub
  rwa [card_product,card_univ,ZMod.card] at le

include S in
theorem Sheet.impossible (h : Grid q p f) (large : 43≤q) (twin : p=q+2) : False := by
  have first := S.rigid h (by omega)
  have size := S.count_main
  have lower : (q-2)*p≤S.indices.card := by
    rw [S.count_indices];exact Nat.mul_le_mul_right _ (by omega)
  have one := S.family.tight h large twin lower
  have upper := one.trans (Nat.add_le_add_right S.projection _)
  rw [S.count_indices,congrArg (fun n => S.main.card*n) twin,Nat.mul_add] at upper
  omega

#print axioms Sheet.impossible
end Torus.Strips

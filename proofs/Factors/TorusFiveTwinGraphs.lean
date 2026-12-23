import TorusFiveTwinBase
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable (T : Twin q p f)

theorem Twin.Yquad (r:P) :
    ∃ a b c : Q, a≠0 ∧ ∀ x:Q, T.Y r x=a*x^2+b*x+c := by
  have arc : Arc (Parabola.graph (T.Y r)) := by
    intro w hw v hv b hb wv wb vb e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    obtain ⟨k,_,rfl⟩ := mem_image.mp hb
    let F (i:Q) := T.S.key r i
    have inj : Function.Injective F := fun _ _ g => (T.S.r _ _).symm.trans
      ((congrArg (fun a => col q (f a)) g).trans (T.S.r _ _))
    apply T.grid.avoid (F i) (F j) (F k)
      (inj.ne (fun g => wv (by rw [g]))) (inj.ne (fun g => wb (by rw [g])))
      (inj.ne (fun g => vb (by rw [g])))
    · apply restore ((T.S.val _ _).trans (T.S.val _ _).symm)
        ((T.S.val _ _).trans (T.S.val _ _).symm)
      simp only [cell,T.S.r]
      exact e
    exact through (t:=(0:P)) (by simp [F,shear,T.S.x]) (by simp [F,shear,T.S.x])
  exact Parabola.quadratic T.grid.left arc

theorem Twin.independent (t c : Q) (r : P) : T.S.value t c r = T.Z c r := by
  obtain ⟨a,b,d,f⟩ := T.S.quad T.grid.swap t c
  obtain ⟨u,v,w,_,g⟩ := T.Zquad c
  have many : 2<T.S.main.card := by rw [T.count.1];exact T.grid.left
  have eq (s) (hs : s∈T.S.main) : (a-u)*s^2+(b-v)*s+(d-w)=0 := by
    have e : T.S.value t c s=T.Z c s := by
      simp only [Sheet.value,Sheet.pick,(mem_filter.mp hs).2,sub_self,mul_zero,add_zero,Twin.Z]
    linear_combination e-f s+g s
  obtain ⟨x,y,z⟩ := Paired.eq_quad many eq
  rw [f,g,sub_eq_zero.mp x,sub_eq_zero.mp y,sub_eq_zero.mp z]

theorem Twin.constant {r:P} (out : r∈T.S.out) (x:Q) : T.Z x r=T.Z 0 r := by
  have ne := sub_ne_zero.mpr (mem_filter.mp out).2
  have e := T.independent (x/(T.S.tag r-T.S.z)) 0 r
  simpa only [Sheet.value,Sheet.pick,div_mul_cancel₀ _ ne,zero_add,Twin.Z] using e

theorem Twin.member {r:P} (hr : r∈T.S.main) (x:Q) : T.S.key r x∈T.S.indices :=
  mem_image.mpr ⟨(r,x),mem_product.mpr ⟨hr,mem_univ _⟩,rfl⟩

#print axioms Twin.Yquad
#print axioms Twin.constant
end Torus.Strips

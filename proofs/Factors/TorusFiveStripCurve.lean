import TorusFiveStripChoice
import TorusFivePairedCode
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable (S : Sheet q p f)

def Sheet.pick (t c : P) (x : Q) := S.key x (c+t*(S.tag x-S.z))
def Sheet.value (t c : P) (x : Q) := high q (f (S.pick t c x))

omit [Fact q.Prime] [Fintype I] in
theorem Sheet.fixed_line (t c : P) (x : Q) : shear t (f (S.pick t c x))=c-t*S.z := by
  rw [shear,Sheet.pick,S.r,S.val]
  ring

omit [Fact q.Prime] [Fintype I] in
theorem Sheet.injective (t c : P) : Function.Injective (S.pick t c) := by
  intro x y he
  simpa only [Sheet.pick,S.x] using congrArg (fun i => col q (f i)) he

theorem Sheet.quad (h : Grid q p f) (t c : P) :
    ∃ a b d : Q, ∀ x, S.value t c x=a*x^2+b*x+d := by
  have arc : Arc (Parabola.graph (S.value t c)) := by
    intro x hx y hy z hz xy xz yz de
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    have inj := S.injective t c
    have eq (b) : cell q (f (S.pick t c b))=Parabola.pt (S.value t c) b :=
      Prod.ext (S.x _ _) rfl
    apply h.avoid (S.pick t c i) (S.pick t c j) (S.pick t c k)
      (inj.ne (fun e => xy (by rw [e]))) (inj.ne (fun e => xz (by rw [e])))
      (inj.ne (fun e => yz (by rw [e])))
    · apply restore ((S.y _ _).trans (S.y _ _).symm) ((S.y _ _).trans (S.y _ _).symm)
      simp only [Sheet.pick] at eq
      rw [eq,eq,eq]
      exact de
    exact through ((S.fixed_line t c j).trans (S.fixed_line t c i).symm)
      ((S.fixed_line t c k).trans (S.fixed_line t c i).symm)
  obtain ⟨a,b,d,_,eq⟩ := Parabola.quadratic h.left arc
  exact ⟨a,b,d,eq⟩

theorem Sheet.sum_quad (h : Grid q p f) (c : P) :
    ∃ a b d : Q, ∀ x, ∑ t:P, S.value t c x=a*x^2+b*x+d := by
  choose a b d e using fun t => S.quad h t c
  refine ⟨∑ t,a t,∑ t,b t,∑ t,d t,?_⟩
  intro x
  simp only [e,sum_add_distrib,Finset.sum_mul]

#print axioms Sheet.sum_quad
end Torus.Strips

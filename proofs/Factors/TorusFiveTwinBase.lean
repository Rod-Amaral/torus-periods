import TorusFiveTwinGrid
namespace Torus.Strips
open Finset
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

structure Twin (q p : ℕ) {I : Type} [Fintype I] (f : I→Point) where
  grid : Grid q p f
  big : 43≤q
  twin : p=q+2
  S : Sheet p q f

variable (T : Twin q p f)

theorem Twin.family : Family f T.S.indices T.S.z T.S.u :=
  fun _ hi => (T.S.family _ hi).symm

theorem Twin.count : T.S.main.card=q ∧ T.S.out.card=2 ∧ T.S.indices.card=q*q ∧
    q*q≤(T.S.indices.image (fun i => cell q (f i))).card + 7 := by
  have large := T.big
  have twin := T.twin
  have h := T.grid
  have a := T.S.rigid h.swap (by omega)
  have both := T.S.count_main
  have ge : q≤T.S.main.card := by omega
  have lower : (q-2)*p≤T.S.indices.card := by
    rw [T.S.count_indices]
    have w := Nat.sub_add_cancel h.left.le
    nlinarith
  have high := T.family.tight h large twin lower
  have le := card_le_univ (T.S.indices.image (fun i => cell q (f i)))
  simp only [XY,Fintype.card_prod,ZMod.card] at le
  have main : T.S.main.card=q := by
    rw [T.S.count_indices] at high
    by_contra! ne
    nlinarith [Nat.mul_le_mul_right q (show q+1≤T.S.main.card by omega)]
  have size := T.S.count_indices.trans (congrArg (fun n => n*q) main)
  rw [size] at high
  exact ⟨main,by omega,size,high⟩

def Twin.Y (r : P) (x : Q) := high q (f (T.S.key r x))
def Twin.Z (x : Q) (r : P) := high p (f (T.S.key r x))

theorem Twin.Zquad (x:Q) :
    ∃ a b c : P, a≠0 ∧ ∀ r:P, T.Z x r=a*r^2+b*r+c := by
  have arc : Arc (Parabola.graph (T.Z x)) := by
    intro w hw v hv b hb wv wb vb e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    obtain ⟨k,_,rfl⟩ := mem_image.mp hb
    let F (i:P) := T.S.key i x
    have inj : Function.Injective F := fun _ _ g => (T.S.x _ _).symm.trans
      ((congrArg (fun a => col p (f a)) g).trans (T.S.x _ _))
    apply T.grid.swap.avoid (F i) (F j) (F k)
      (inj.ne (fun g => wv (by rw [g]))) (inj.ne (fun g => wb (by rw [g])))
      (inj.ne (fun g => vb (by rw [g])))
    · apply restore ((T.S.y _ _).trans (T.S.y _ _).symm) ((T.S.y _ _).trans (T.S.y _ _).symm)
      simp only [cell,T.S.x]
      exact e
    exact through (t:=(0:Q)) (by simp [F,shear,T.S.r]) (by simp [F,shear,T.S.r])
  exact Parabola.quadratic T.grid.right arc

#print axioms Twin.count
#print axioms Twin.Zquad
end Torus.Strips

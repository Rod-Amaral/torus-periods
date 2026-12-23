import TorusFiveAxleDown
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {f:ℕ→ZMod 2} {i l A B:ZMod 2}
local notation "bit" => (1:ZMod 2)

variable {R S:ZMod 2}
structure Origin (a n:ℕ) (z:ℕ→ℤ) (f:ℕ→ZMod 2) (A i l R S:ZMod 2) : Prop where
  ok : Feasible 2 (a+3) n z
  base : Prefix 2 (a+3) 1 z
  col : Tint 2 (a+3) 1 z f
  li : l≠i
  sr : S≠R
  out : ∀ x<2^(a+2),f (put l x)≠A
  rare : ∀ y<2^(a+1),f (put i (put R y))=A
  rest : ∀ y<2^(a+1),f (put i (put S y))≠A
  full : ∀ x<2^(a+3), f x≠A → ∀ d≤2, load (a+3) d bit z x=2^(a+2)

theorem agree_two (u v w:ZMod 2) (hu:u≠w) (hv:v≠w) : u=v :=
  (by decide : ∀ u v w:ZMod 2, u≠w → v≠w → u=v) _ _ _ hu hv

variable (h:Origin a n z f A i l R S)
include h

theorem Origin.single : Prefix 2 (a+2) 1 (child z l) := by
  intro x hx y hy
  have e : (4:ℤ) ∣ z (put l y)-z (put l x) :=
    (h.col.diff (put_lt l hx) (put_lt l hy)).mp (agree_two _ _ _ (h.out _ hx) (h.out _ hy))
  rw [dy h.ok.lip] at e
  norm_num at e ⊢
  omega

theorem Origin.active : Active (root 2 (child z i)) := by
  refine ⟨R,S,?_⟩
  rw [ne_eq,root,root,ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
  intro d
  have p : 0<2^(a+1):=by positivity
  apply h.rest 0 p
  rw [← h.rare 0 p,eq_comm]
  apply (h.col.diff (put_lt i (put_lt R p)) (put_lt i (put_lt S p))).mpr
  rw [dy h.ok.lip]
  simpa [put] using mul_dvd_mul_left (↑(2:ℕ):ℤ) d

theorem Origin.steady (j:ZMod 2) (hy:y<2^(a+1)) :
    (8:ℤ) ∣ z (put i (put j y))-z (put i (put j 0)) := by
  have g := h.ok.subtree i
  have q := no_second g.lip g.free h.active j
  have e := q.deep (Lip.sub g.lip j) (by positivity:0<2^(a+1)) hy (k:=0) (by simp)
  rw [dy h.ok.lip,dy g.lip]
  change (2:ℤ)*(2*2) ∣ _
  exact mul_dvd_mul_left _ (mul_dvd_mul_left _ e)

theorem Origin.gap (hx:x<2^(a+2)) (hy:y<2^(a+1)) :
    Exact 2 1 (z (put i (put R y))-z (put l x)) := by
  refine ⟨h.base _ (put_lt l hx) _ (put_lt i (put_lt R hy)),fun d => h.out _ hx ?_⟩
  exact ((h.col.diff (put_lt l hx) (put_lt i (put_lt R hy))).mpr d).trans (h.rare _ hy)

theorem Origin.close (hx:x<2^(a+2)) :
    (4:ℤ)∣z (put i (put S 0))-z (put l x) := by
  have p : 0<2^(a+1):=by positivity
  exact (h.col.diff (put_lt l hx) (put_lt i (put_lt S p))).mp
    (agree_two _ _ _ (h.out _ hx) (h.rest _ p))

#print axioms Origin.steady
#print axioms Origin.gap
end Torus.Pencil

import TorusFiveEightRectDirs

/-! The opposite parity class, indexed by slopes from the first of the two points. -/
namespace Torus.Rectangle8
open Torus.TwentyFour (ok3)

structure Fan (m : H) (w : H → H) : Prop where
  inj : Function.Injective (fun t => other m t (w t))
  safe : ∀ i j k, i≠j → i≠k → j≠k →
    ok3 (X i (w i)) (X j (w j)) (X k (w k)) (w i) (w j) (w k)

theorem shift {i j k a b c : H} (h : ok3 (X (i+1) a) (X (j+1) b) (X (k+1) c) a b c) :
    ok3 (X i a) (X j b) (X k c) a b c := by
  intro t
  constructor
  · intro l r
    apply (h ((2*t+1)*t)).1
    · unfold X at l ⊢
      linear_combination (2*t+1)*l - (b-a)*odd t
    unfold X at r ⊢
    linear_combination (2*t+1)*r - (c-a)*odd t
  intro l r
  apply (h (t+2)).2
  · unfold X at l ⊢
    linear_combination l
  unfold X at r ⊢
  linear_combination r

variable {m : H} {w : H → H}
theorem Fan.rotate (F : Fan m w) : Fan m (fun t => w (t+1)) := by
  constructor
  · intro i j e
    suffices i+1=j+1 from add_right_cancel this
    apply F.inj
    dsimp only [other] at e ⊢
    linear_combination e
  intro i j k ij ik jk
  exact shift (F.safe (i+1) (j+1) (k+1) (by simpa) (by simpa) (by simpa))

theorem square : ∀ a : H, 4*a ≠ 0 → a*a=1 := by decide +kernel
theorem lowX (i a : H) : 4*X i a=4*i := by
  have e : (8:H)=0 := by decide
  unfold X
  linear_combination i*a*e

theorem Fan.avoid (F : Fan m w) (i j k : H) (ij : i≠j) (ik : 4*i≠4*k)
    (jk : 4*j≠4*k) : off i j k (w i) (w j) (w k) := by
  have ok := F.safe i j k ij (fun e => ik (e ▸ rfl)) (fun e => jk (e ▸ rfl))
  have sq := square (X k (w k)-X i (w i)) (by rw [mul_sub,lowX,lowX,sub_ne_zero];exact ik.symm)
  intro e
  let d := X k (w k)-X i (w i)
  apply (ok (d*(w k-w i))).1
  · dsimp [d]
    linear_combination -(X k (w k)-X i (w i))*e - (w j-w i)*sq
  dsimp [d]
  linear_combination -(w k-w i)*sq

theorem Fan.test (F : Fan m w) : profile m (w 0) (w 2) (w 4) (w 6) := by
  refine ⟨F.inj.ne (a₁:=0) (a₂:=2) ?_,F.inj.ne (a₁:=0) (a₂:=4) ?_,
    F.inj.ne (a₁:=0) (a₂:=6) ?_,F.inj.ne (a₁:=2) (a₂:=4) ?_,
    F.inj.ne (a₁:=2) (a₂:=6) ?_,F.inj.ne (a₁:=4) (a₂:=6) ?_,
    F.safe 0 2 4 ?_ ?_ ?_, F.safe 0 2 6 ?_ ?_ ?_, F.safe 0 4 6 ?_ ?_ ?_,
    F.safe 2 4 6 ?_ ?_ ?_⟩ <;> decide

theorem Fan.best (F : Fan m w) (k : H) (hk : 4*k ≠ 0) :
    spare (w 0) (w 2) (w 4) (w 6) k (w k) := by
  have a : 4*0≠4*k := hk.symm
  have b : 4*2≠4*k := hk.symm
  have c : 4*4≠4*k := hk.symm
  have d : 4*6≠4*k := hk.symm
  exact ⟨F.avoid 0 2 _ (by decide) a b,F.avoid 0 4 _ (by decide) a c,
    F.avoid 0 6 _ (by decide) a d,F.avoid 2 4 _ (by decide) b c,
    F.avoid 2 6 _ (by decide) b d,F.avoid 4 6 _ (by decide) c d⟩

#print axioms Fan.best
end Torus.Rectangle8

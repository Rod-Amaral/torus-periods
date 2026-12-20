import TorusFiveForm

/-! Complete the square in the first varying digit, keeping integer carries. -/
namespace Torus.Five.Profile.Form
open Torus.Pencil Balanced
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a b t A C u v p X Y : ℤ}

theorem rebase (o : Occurs T d a b t u v) (dx : u ≡ p+X [ZMOD 25])
    (dy : v ≡ C+A*Y [ZMOD 25]) :
    Occurs T d (a+5^(d+1)*(b*C)) (b*A) (t+5*p) X Y := by
  obtain ⟨i,hi,vi⟩ := o
  refine ⟨i,hi.trans ?_,vi.trans ?_⟩
  · rw [add_assoc,← mul_add]
    exact (Int.ModEq.mul_left' dx).add_left _
  rw [add_assoc,show (5:ℤ)^(d+1)*(b*C)+5^(d+1)*(b*A*Y) = 5^(d+1)*(b*(C+A*Y)) by ring,
    show (5:ℤ)^(3+d)=5^(d+1)*25 by ring]
  exact (Int.ModEq.mul_left' (dy.mul_left b)).add_left _

def turn (A h : ℤ) := if A=2 then -h/2 else h/2
def flip (A h r : ℤ) := if A = -2 ∧ h = -2 then -r else r
def factor (A : ℤ) := if A=2 then (1:ℤ) else 2

theorem signs {h r : ℤ} (ha : A = 2 ∨ A = -2) (hh : Curve.height h)
    (hr : r = 1 ∨ r = -1) :
    tag (turn A h) ∧ (flip A h r = 1 ∨ flip A h r = -1) ∧
    ((turn A h:ℤ):K) = A*(h:K) ∧
    ((flip A h r:ℤ):K)*arm (turn A h) = (r:K)*Curve.rate h*factor A := by
  rcases ha with rfl|rfl <;> rcases hh with rfl|rfl|rfl <;> rcases hr with rfl|rfl <;>
    unfold tag <;> decide +kernel

def pos (z : K) (i : ℤ) := z + (i:K)
def liftCenter (G : Form) (z : K) (i : ℤ) :=
  G.X (pos z i) + (rep (pos z i)-rep z-i)/5

theorem adjust (G : Form) (z : K) (i h r : ℤ)
    (ha : A=2 ∨ A= -2) (hh : Curve.height h) (hr : r=1 ∨ r= -1) :
    rep (pos z i) + 5*(G.X (pos z i)+flip A h r*arm (turn A h)*G.R (pos z i)) ≡
      rep z + (i+5*(G.liftCenter z i + r*(Curve.rate h*(factor A*G.R (pos z i)))))
        [ZMOD 25] := by
  have ed : (5:ℤ) ∣ rep (pos z i)-rep z-i := by
    apply five_dvd
    simp only [Int.cast_sub,cast_rep,pos]
    ring
  have eh : (5:ℤ) ∣ flip A h r*arm (turn A h)-r*Curve.rate h*factor A := by
    apply five_dvd
    push_cast
    exact sub_eq_zero.mpr (signs ha hh hr).2.2.2
  obtain ⟨q,hq⟩ := eh
  rw [Int.modEq_iff_dvd]
  refine ⟨-q*G.R (pos z i),?_⟩
  unfold liftCenter
  linear_combination (Int.mul_ediv_cancel' ed) - 5*G.R (pos z i)*hq

def curve (G : Form) (z : K) (A C : ℤ) (ha : A=2 ∨ A= -2) : Curve where
  center := G.liftCenter z
  radius i := factor A*G.R (pos z i)
  W i h := next (G.Y (pos z i) (turn A h)) C A (i^2+h)
  nz i := by
    rw [Int.cast_mul]
    exact mul_ne_zero (by rcases ha with rfl|rfl <;> decide +kernel) (G.unit _)

#print axioms adjust
end Torus.Five.Profile.Form

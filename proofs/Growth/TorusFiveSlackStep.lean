import TorusFiveLossMetric
import TorusFivePeakFour
namespace Torus.Pencil
open Finset Torus.Tree Torus.Square
variable {p a n : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
local notation "F" => ZMod p
variable {d b k x y h:ℕ} {r i l:ZMod p} {S:Finset (ℕ × ZMod p)}


def gap (a d:ℕ) (r:F) (z:ℕ→ℤ) (x:ℕ) : ℕ :=
  (range (p^a)).sup (fun y=>if (p:ℤ)^d∣z y-z x then load a d r z y-load a d r z x else 0)

omit [Fact p.Prime] in
theorem gap_le {w:ℕ} (u:∀y<p^a,(p:ℤ)^d∣z y-z x→load a d r z y≤load a d r z x+w) :
    gap a d r z x≤w := by
  apply Finset.sup_le
  intro y hy
  split
  next v=>have:=u y (mem_range.mp hy) v;omega
  exact Nat.zero_le _

omit [Fact p.Prime] in
theorem le_gap (hy:y<p^a) (v:(p:ℤ)^d∣z y-z x) (r:F) :
    load a d r z y≤load a d r z x+gap a d r z x := by
  have t:=le_sup (s:=range (p^a)) (f:=fun u=>if (p:ℤ)^d∣z u-z x then
    load a d r z u-load a d r z x else 0) (mem_range.mpr hy)
  rw [ite_eq_left v] at t
  change _≤gap a d r z x at t
  omega

theorem gap_branch (hz:Lip p z) (i:F) (a d x:ℕ) (r:F) :
    p*gap a d r (child z i) x≤gap (a+1) d r z (put i x) := by
  simp only [gap]
  obtain ⟨y,hy,v⟩:=exists_mem_eq_sup _ (nonempty_range_iff.mpr (pow_ne_zero a (prime p).ne_zero))
    (fun u=>if (p:ℤ)^d∣child z i u-child z i x then
      load a d r (child z i) u-load a d r (child z i) x else 0)
  rw [v]
  split
  next w=>
    have s:(p:ℤ)^d∣z (put i y)-z (put i x):=by rw [dy hz];exact dvd_mul_of_dvd_right w _
    have g:=le_gap (put_lt i (mem_range.mp hy)) s r
    rw [load_step hz,load_step hz,identical_cross hz w] at g
    rw [Nat.mul_sub]
    change _≤gap (a+1) d r z (put i x)
    omega
  simp

theorem gap_shift (hz:Lip p z) (q:Quiet p a z) (hx:x<p^a) (d:ℕ) (r:F) :
    gap a d r (Torus.Tree.cut p a z) x≤gap a (d+1) r z x := by
  apply gap_le
  intro y hy w
  have u:(p:ℤ)^(d+1)∣z y-z x:=by rw [cut_diff hz q hx hy,pow_succ'];exact mul_dvd_mul_left _ w
  have e:=le_gap hy u r
  rwa [shift_load hz q _ _ hy,shift_load hz q _ _ hx] at e

theorem Shield.gap (g:Shield p a d z x r) : p^a≤Pencil.gap (a+1) d r z x := by
  obtain ⟨_,empty,y,hy,u,w⟩:=g
  simpa only [empty,w,zero_add] using le_gap hy u r

#print axioms gap_branch
#print axioms gap_shift

end Torus.Pencil

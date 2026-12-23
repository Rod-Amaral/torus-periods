import TorusFiveDepthThree
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def Room (a n:ℕ) (z:ℕ→ℤ) := ∀x<3^(a+3),∀d:ℕ,2≤d→d≤n+3→∀r:T,d=n+3 ∨ r≠0→
    2*3^(a+2) + gap (a+3) d r z x ≤ early (a+3) z x

def Next (a:ℕ) (z:ℕ→ℤ) := ∀x<3^(a+3),
    4*3^(a+2) ≤ early (a+3) z x + load (a+3) 2 (1:T) z x + load (a+3) 2 (2:T) z x

theorem lower_prefix (hz:Lip 3 z) (B:Prefix 3 (a+1) (d+1) z) (i:T) :
    Prefix 3 a d (child z i) := by
  intro x hx y hy
  have g:=B _ (put_lt i hx) _ (put_lt i hy)
  rw [dy hz,pow_succ'] at g
  exact (mul_dvd_mul_iff_left (by decide:((3:ℕ):ℤ)≠0)).mp g

theorem in_prefix (hz:Lip 3 z) (B:Prefix 3 (a+1) (d+1) z) (i:T) (hx:x<3^a) (nr:r≠0) :
    load (a+1) d r z (put i x)=3*load a d r (child z i) x:=by
  rw [load_step hz]
  have w:cross a d r z i x=0:=by
    apply sum_eq_zero
    intro l _
    apply sum_eq_zero
    intro y hy
    apply ite_eq_right
    rintro ⟨li,m⟩
    exact (match_fixed nr li m).2 (B _ (put_lt i hx) _ (put_lt l (mem_range.mp hy)))
  rw [w,zero_add]

theorem steps (hz:Lip 3 z) (B:Prefix 3 (a+1) 2 z) (i:T) (hx:x<3^a) :
    early (a+1) z (put i x)=3*early a (child z i) x := by
  have W:=B.lower (by decide:0+1≤2)
  rw [early,early,in_prefix hz W i hx (by decide:(1:T)≠0),
    in_prefix hz W i hx (by decide:(2:T)≠0),
    in_prefix hz B i hx (by decide:(1:T)≠0),in_prefix hz B i hx (by decide:(2:T)≠0)]
  ring

theorem Room.child_ok (u:Room (a+1) n z) (hz:Lip 3 z)
    (B:Prefix 3 (a+4) 2 z) (i:T) : Room a n (child z i) := by
  intro x hx d hd le r nr
  have g:=u _ (put_lt i hx) d hd le r nr
  rw [show a+1+3=a+4 from rfl,show a+1+2=a+3 from rfl,steps hz B i hx,pow_succ' 3 (a+2)] at g
  have f:=gap_branch hz i (a+3) d x r
  rw [show a+3+1=a+4 from rfl] at f
  omega

theorem Next.child_ok (u:Next (a+1) z) (hz:Lip 3 z)
    (B:Prefix 3 (a+4) 3 z) (i:T) : Next a (child z i) := by
  intro x hx
  have g:=u _ (put_lt i hx)
  rw [show a+1+3=a+4 from rfl,show a+1+2=a+3 from rfl,
    steps hz (B.lower (by decide:2≤3)) i hx,in_prefix hz B i hx (by decide:(1:T)≠0),
    in_prefix hz B i hx (by decide:(2:T)≠0),pow_succ' 3 (a+2)] at g
  omega

#print axioms Room.child_ok
#print axioms Next.child_ok

end Torus.Pencil.Trio.Deeper

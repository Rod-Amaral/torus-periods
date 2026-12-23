import TorusFiveDuplexCheck
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem row_upper (H:Label z) (h:Feasible 3 2 (n+6) z)
    (flat:¬Active (root 3 z)) (act:∀i:T,Active (root 3 (child z i)))
    (f:color z i j=frequent H i) (o:openRay (frequent H) (single H) i)
    : early 2 z (put i j.val) ≤ 3+core (frequent H) (single H) i 1 +
      core (frequent H) (single H) i 2 := by
  obtain ⟨s,ns,m⟩:=unit_gap (a:=0) H h (act i) f (by decide:0<3^0)
  norm_num [put_zero] at m
  have P:=put_lt i (val_lt j)
  have lim (r:T) (ne:r≠0):load 2 0 r z (put i j.val)+gap 2 0 r z (put i j.val)≤3:=by
    have a:gap 2 0 r z (put i j.val)≤3-load 2 0 r z (put i j.val):=by
      apply gap_le
      intro y hy _
      have u:=load_any (d:=0) h.free hy ne
      norm_num at u
      omega
    have u:=load_any (d:=0) h.free P ne
    norm_num at u
    omega
  unfold early
  have l:=direct H h flat (i:=i) (j:=j) (r:=1) (by decide) (by rw [f];exact o.1)
  have g:=direct H h flat (i:=i) (j:=j) (r:=2) (by decide) (by rw [f];exact o.2)
  rw [l,g,f]
  unfold core
  have a:=lim 1 (by decide)
  have b:=lim 2 (by decide)
  rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) s ns with rfl|rfl <;> omega


def Both (a:ℕ) (z:ℕ→ℤ) := ∀s:T,s≠0→Pin a z s

theorem Both.down (b:Both (a+1) z) (hz:Lip 3 z) (i:T) : Both a (child z i) :=
  fun s ns=>(b s ns).move hz i

theorem Both.fits (b:Both 0 z) (H:Label z) (h:Feasible 3 2 (n+6) z)
    (flat:¬Active (root 3 z)) (i j:T) (nr:r≠0) :
    ray (frequent H) (single H) i (color z i j) r≤2:=by
  by_contra! hgt
  have g:=direct H h flat (i:=i) (j:=j) nr (by omega)
  have f:=b r nr _ (put_lt i (val_lt j))
  rw [g] at f
  norm_num at f
  omega

theorem Both.profile (b:Both 0 z) (H:Label z) (h:Feasible 3 2 (n+6) z)
    (flat:¬Active (root 3 z)) :
    ∃m t:T,∃p:Bool,m≠t ∧ (∀c:T,quantity (frequent H) (single H) c=heads m t c p) ∧
    (p=true → unified (frequent H) (single H) m t) ∧
    (p=false → divided (frequent H) (single H) m) :=
  codes _ _ H.rare fun i=>⟨b.fits H h flat i (H.A i) (by decide),b.fits H h flat i (H.A i) (by decide),
    b.fits H h flat i (H.C i) (by decide),b.fits H h flat i (H.C i) (by decide)⟩

#print axioms row_upper
#print axioms Both.profile

end Torus.Pencil.Trio.Deeper

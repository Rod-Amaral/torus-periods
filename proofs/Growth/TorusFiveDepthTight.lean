import TorusFiveDepthBase
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

def Tight (n:ℕ) (z:ℕ→ℤ) (e:ℕ) :=
  ∀ x<3^2,∀d:ℕ,2≤d→d≤n+3→∀r:T,d=n+3 ∨ r≠0→
    6+gap 2 d r z x+e ≤ load 2 0 (1:T) z x + load 2 0 (2:T) z x + load 2 1 (1:T) z x + load 2 1 (2:T) z x

variable {e:ℕ}

theorem Tight.cost (B:Tight n z e) (H:Label z) (h:Feasible 3 2 (n+6) z)
    (flat:¬Active (root 3 z)) (act:∀i:T,Active (root 3 (child z i)))
    (f:color z i j=frequent H i) (o:openRay (frequent H) (single H) i)
    (hd:2≤d) (le:d≤n+3) (nr:d=n+3 ∨ r≠0) :
    3+gap 2 d r z (put i j.val)+e ≤ core (frequent H) (single H) i 1 +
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
  have t:=B _ P d hd le r nr
  have l:=direct H h flat (i:=i) (j:=j) (r:=1) (by decide) (by rw [f];exact o.1)
  have g:=direct H h flat (i:=i) (j:=j) (r:=2) (by decide) (by rw [f];exact o.2)
  rw [l,g,f] at t
  unfold core
  have a:=lim 1 (by decide)
  have b:=lim 2 (by decide)
  rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) s ns with rfl|rfl <;> omega

theorem Tight.shape (B:Tight n z e) (H:Label z) (h:Feasible 3 2 (n+6) z)
    (flat:¬Active (root 3 z)) (act:∀i:T,Active (root 3 (child z i))) :
    reduced (frequent H) (single H) := by
  have sh:sharp (frequent H) (single H):=by
    have L:=check_sharp_all (frequent H 0) (frequent H 1) (frequent H 2)
      (single H 0) (single H 1) (single H 2)
    rwa [recode,recode] at L
  rcases sh H.rare (fun i=>⟨maximum H h flat i (H.A i) (by decide),
    maximum H h flat i (H.A i) (by decide),maximum H h flat i (H.C i) (by decide),
    maximum H h flat i (H.C i) (by decide)⟩) with ⟨i,o,m⟩|⟨i,p,u,v⟩|g
  · have f:color z i (H.A i)=frequent H i:=rfl
    have:=B.cost H h flat act f o (d:=n+3) (r:=0) (by omega) le_rfl (.inl rfl)
    omega
  · obtain ⟨d,hd,le,l,j,r,w,f,nr,G⟩:=deep_gap (b:=n+3) H h flat p (by omega)
    rcases w with rfl|rfl
    · have:=B.cost H h flat act f p.2.2.1 hd le nr
      omega
    have:=B.cost H h flat act f p.2.2.2.1 hd le nr
    omega
  exact g

theorem funded.tight (F:funded n z) (hz:Lip 3 z) (flat:¬Active (root 3 z)) (B:Prefix 3 3 2 z) (i:T) :
    Tight n (child z i) 0 := by
  intro x hx d hd le r nr
  have g:=F _ (put_lt i hx) d hd le r nr
  rw [early_scale hz flat B i hx] at g
  have v:=gap_branch hz i 2 d x r
  change _≤gap 3 d r z (put i x) at v
  unfold early at g
  omega

#print axioms Tight.shape

end Torus.Pencil.Trio.Deeper

import TorusFiveCodeLevel
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


theorem early_scale (hz:Lip 3 z) (flat:¬Active (root 3 z)) (B:Prefix 3 3 2 z) (i:T)
    (hx:x<3^2) : early 3 z (put i x)=3*early 2 (child z i) x := by
  have E (r:T) (nr:r≠0):load 3 1 r z (put i x)=3*load 2 1 r (child z i) x:=by
    rw [load_step hz]
    have w:cross 2 1 r z i x=0:=by
      apply sum_eq_zero
      intro l _
      apply sum_eq_zero
      intro y hy
      apply ite_eq_right
      rintro ⟨li,m⟩
      exact (match_fixed nr li m).2 (B _ (put_lt i hx) _ (put_lt l (mem_range.mp hy)))
    rw [w,zero_add]
  rw [early,early,low_clear hz flat (by decide:(1:T)≠0),low_clear hz flat (by decide:(2:T)≠0),
    E 1 (by decide),E 2 (by decide)]
  ring

def ragged (z:ℕ→ℤ) (i:T) :=
  ∀ x<3^2,∀s:T,s≠0→0<cross 2 2 s z i x ∧ cross 2 2 s z i x%3=2

theorem funded.tight (F:funded z) (hz:Lip 3 z) (flat:¬Active (root 3 z)) (B:Prefix 3 3 2 z) (i:T) :
    Tight (child z i) 0 := by
  intro x hx d hd le r nr
  have g:=F _ (put_lt i hx) d hd le r nr
  rw [early_scale hz flat B i hx] at g
  have v:=gap_branch hz i 2 d x r
  change _≤gap 3 d r z (put i x) at v
  unfold early at g
  omega

theorem ragged.impossible (g:ragged z i) (bal:balanced z) (h:Feasible 3 3 7 z)
    (flat:¬Active (root 3 z)) (B:Prefix 3 3 2 z)
    (f:¬Active (root 3 (child z i))) (a:∀t:T,Active (root 3 (child (child z i) t))) :
    False := by
  have L (x:ℕ) (hx:x<3^2) (s:T) (ns:s≠0) :
      load 3 2 s z (put i x)<9 ∧ load 2 2 s (child z i) x<3:=by
    have m:=load_any (d:=2) h.free (put_lt i hx) ns
    obtain ⟨p,v⟩:=g x hx s ns
    norm_num at m
    rw [load_step h.lip] at m ⊢
    omega
  have e:Tight (child z i) 1:=by
    intro x hx d hd le r nr
    obtain ⟨s,ns,n⟩:=(by decide:∀r:T,∃s:T,s≠0 ∧ s≠r) r
    have t:=bal _ (put_lt i hx) d hd le r nr s ns (fun _=>n)
    rw [early_scale h.lip flat B i hx,early] at t
    have v:=gap_branch h.lip i 2 d x r
    change _≤gap 3 d r z (put i x) at v
    have:=(L x hx s ns).1
    omega
  obtain ⟨H⟩:=label_exists (h.restrict i) a
  exact e.endgame H (h.restrict i) f a (fun x hx r nr=>(L x hx r nr).2)

#print axioms ragged.impossible

end Torus.Pencil.Trio

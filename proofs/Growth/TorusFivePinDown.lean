import TorusFivePinThree
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ}

theorem Weak.unpin (u:Weak a n z) (h:Feasible 3 A N Z) (le:N≤2*A+1)
    (v:Below 3 A N Z (a+2) (n+6+a) z) (live:¬Quiet 3 (a+2) z)
    (B:Prefix 3 (a+2) a z) (ns:s≠0) (p:Pin a z s) : False := by
  induction a generalizing z with
  | zero=>
    have H:=v.valid h
    exact u.no_small H ns p (v.no_exit (by decide) h le live (u.flat H ns p))
  | succ a ih=>
    have H:=v.valid h
    have L:=v.no_exit (by decide) h le live B.flat
    have W:Prefix 3 (a+3) 2 z:=by
      cases a with
      | zero=>exact H.live_join B.flat L (fun i=>
          fixed_low (Lip.sub H.lip i) (u.one_more H ns p B.flat i) 1)
      | succ k=>exact B.lower (by omega)
    exact ih (u.move H.lip W 0) (v.branch 0) (L 0) (lower_prefix H.lip B 0) (p.move H.lip 0)

#print axioms Weak.unpin

end Torus.Pencil.Trio.Deeper

import TorusFiveDuplexReject
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable {A N:ℕ} {Z:ℕ→ℤ} {k c:ZMod 3} {f:ℕ→ZMod 3}

theorem Grid.impossible (G:Grid n z) : False:=by
  let H (i:T):Label (child z i):=Classical.choice (label_exists (G.ok.restrict i) (G.act i))
  choose m t b ne f u v using fun i:T=>
    (G.both.down G.ok.lip i).profile (H i) (G.ok.restrict i) (G.first i)
  have no (i:T):=G.exclusion (H i) (u i) (v i)
  have g:=loses_all (m 0) (t 0) (m 1) (t 1) (m 2) (t 2) (b 0) (b 1) (b 2) (ne 0) (ne 1) (ne 2)
  have F:(fun i c:T=>if i=0 then heads (m 0) (t 0) c (b 0) else
      if i=1 then heads (m 1) (t 1) c (b 1) else heads (m 2) (t 2) c (b 2))=countC z:=by
    funext i c
    rw [countC,(H i).size_color,f]
    rcases (by decide:∀i:T,i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;>norm_num [(by decide:(2:T)≠0),(by decide:(2:T)≠1)]
  rw [F] at g
  rcases g (fun i c h=>⟨G.upper i c h (by decide),G.upper i c h (by decide)⟩) with q|q|q
  · exact no 0 q
  · exact no 1 q
  exact no 2 q

theorem Demand.unpin (u:Demand a n z) (h:Feasible 3 A N Z) (le:N≤2*A+1)
    (v:Below 3 A N Z (a+3) (n+7+a) z) (live:¬Quiet 3 (a+3) z)
    (B:Prefix 3 (a+3) (a+1) z) (p:Both (a+1) z) : False := by
  induction a generalizing z with
  | zero=>
    have H:Feasible 3 3 (n+7) z:=v.valid h
    have L:Live z:=v.no_exit (by decide) h le live B.flat
    have W:=u.flat H p B.flat
    have Q:Prefix 3 3 2 z:=H.live_join B.flat L (fun i=>
      fixed_low (Lip.sub H.lip i) (W i) 1)
    refine Grid.impossible (n:=n) (z:=z) ⟨H,Q,?_,u,p⟩
    intro i j
    have F:=Below.no_exit (by decide) h le (v.branch i) (L i) (W i) j
    exact Classical.byContradiction fun e=>F
      (all_quiet ((H.restrict i).restrict j).lip e (fun _=>zero_quiet 3 _))
  | succ a ih=>
    have H:=v.valid h
    exact ih (u.move H.lip (B.lower (by omega)) 0) (v.branch 0)
      (v.no_exit (by decide) h le live B.flat 0) (lower_prefix H.lip B 0) (p.down H.lip 0)

#print axioms Grid.impossible
#print axioms Demand.unpin

end Torus.Pencil.Trio.Deeper

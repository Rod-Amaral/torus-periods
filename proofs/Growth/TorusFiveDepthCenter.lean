import TorusFiveDepthGroup
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


variable (G:Team n z)
include G

theorem Team.bounds (i:T) (hx:x<3^2) (nr:r≠0) :
    load 3 2 r z (put i x) ≤ 8 ∧ load 2 2 r (child z i) x<3 := by
  obtain ⟨j,y,hy,rfl⟩:=breakdown hx
  obtain ⟨k,rfl⟩:∃k:T,y=k.val:=⟨↑y,(ZMod.val_natCast_of_lt hy).symm⟩
  have B:=load_any (d:=2) G.ok.free (put_lt i hx) nr
  have E:=G.cross i j k (i+1) (i-1) r (by simp) (by simp) ((by decide:∀i:T,i-1≠i+1) i)
  rw [load_step G.ok.lip,E] at B ⊢
  have u:=G.count (i+1) (color (child z i) j k+r*((i+1)-i))
  have v:=G.count (i-1) (color (child z i) j k+r*((i-1)-i))
  norm_num only [Nat.reducePow] at B
  omega

theorem Team.center (H:Label (child z i)) (p:forkRow (frequent H) (single H) j)
    (nr:r≠0) : Tree.cross 2 2 r z i (put j (H.A j).val)=8 := by
  have hx:=put_lt j (val_lt (H.A j))
  have E:=fork_early H (G.ok.restrict i) (G.first i) (G.act i j) p
  have w:=G.full _ (put_lt i hx)
  rw [early_scale G.ok.lip G.flat G.pre i hx] at w
  have P (s:T) (ns:s≠0):load 3 2 s z (put i (put j (H.A j).val))≥7:=by
    have a:=(G.bounds i hx (by decide:(1:T)≠0)).1
    have b:=(G.bounds i hx (by decide:(2:T)≠0)).1
    rcases (by decide:∀r:T,r≠0→ r=1 ∨ r=2) s ns with rfl|rfl <;> omega
  have L (s:T) (ns:s≠0) : gap 2 2 s (child z i) (put j (H.A j).val)=0:=by
    have g:gap 3 2 s z (put i (put j (H.A j).val))≤2:=by
      apply gap_le
      intro y hy _
      have a:=load_any (d:=2) G.ok.free hy ns
      norm_num at a
      have:=P s ns
      omega
    have f:=gap_branch G.ok.lip i 2 2 (put j (H.A j).val) s
    norm_num at f
    omega
  have u:=fork_empty H (G.ok.restrict i) (G.first i) L
    (fun _ hx _ ns=>(G.bounds i hx ns).2) p r nr
  have m:=P r nr
  rw [load_step G.ok.lip,u] at m
  have D:=G.cross i j (H.A j) (i+1) (i-1) r (by simp) (by simp) ((by decide:∀i:T,i-1≠i+1) i)
  rw [D] at m ⊢
  have a:=G.count (i+1) (color (child z i) j (H.A j)+r*((i+1)-i))
  have b:=G.count (i-1) (color (child z i) j (H.A j)+r*((i-1)-i))
  omega

#print axioms Team.center

end Torus.Pencil.Trio.Deeper

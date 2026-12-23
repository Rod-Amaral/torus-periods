import TorusFiveDepthEmpty
namespace Torus.Pencil.Trio.Deeper
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}


def paid (z:ℕ→ℤ) := ∀x<3^3,36≤early 3 z x+load 3 2 (1:T) z x+load 3 2 (2:T) z x

structure Team (n:ℕ) (z:ℕ→ℤ) : Prop where
  ok:Feasible 3 3 (n+7) z
  flat:¬Active (root 3 z)
  live:Live z
  branch:∀i:T,¬Active (root 3 (child z i))→∀j:T,Active (root 3 (child (child z i) j))
  cost:funded n z
  full:paid z

def countC (z:ℕ→ℤ) (i c:T) := ∑t:T,∑u:T,if color (child z i) t u=c then (1:ℕ) else 0
variable (G:Team n z)
include G

theorem Team.first (i:T) : ¬Active (root 3 (child z i)) :=
  G.cost.flat_all G.ok G.flat G.live i

theorem Team.act (i:T):∀j:T,Active (root 3 (child (child z i) j)):=G.branch i (G.first i)

theorem Team.pre : Prefix 3 3 2 z :=
  G.ok.live_join G.flat G.live (fun i=>fixed_low (Lip.sub G.ok.lip i) (G.first i) 1)

theorem Team.shape (H:Label (child z i)) : reduced (frequent H) (single H) :=
  (G.cost.tight G.ok.lip G.flat G.pre i).shape H (G.ok.restrict i) (G.first i) (G.act i)

theorem Team.count (i c:T) : countC z i c=1 ∨ countC z i c=4 := by
  obtain ⟨H⟩:=label_exists (G.ok.restrict i) (G.act i)
  rw [countC,H.size_color]
  exact (G.shape H).1 _

theorem Team.cross (i j k l s r:T) (li:l≠i) (si:s≠i) (sl:s≠l) :
    cross 2 2 r z i (put j k.val)=
    countC z l (color (child z i) j k+r*(l-i))+
    countC z s (color (child z i) j k+r*(s-i)):=by
  have E (l:T) (ne:l≠i):
      (∑ y∈range (3^2),if l≠i ∧ matchAt 3 2 0 r ((put l y:ℤ)-put i (put j k.val))
        (z (put l y)-z (put i (put j k.val))) then 1 else 0)=
        countC z l (color (child z i) j k+r*(l-i)):=by
    rw [sum_digits 3 1]
    simp_rw [sum_digits 3 0]
    simp only [pow_zero,sum_range_one,put_zero,ne,ne_eq,not_false_eq_true,true_and,
      match_three G.ok.lip G.flat G.pre,countC]
  rw [Tree.cross,three i l s li.symm si.symm sl.symm,sum_insert (by simp [li.symm,si.symm]),
    sum_insert (by simp [sl.symm]),sum_singleton,E l li,E s si]
  simp

#print axioms Team.cross

end Torus.Pencil.Trio.Deeper

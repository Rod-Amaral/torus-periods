import TorusFiveTrioSync
namespace Torus.Pencil.Trio
open Finset Torus.Tree Torus.Square
variable {a n d b x:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j l r s t u v w:ZMod 3} {M R:ZMod 3→ZMod 3}

variable {c:ZMod 3} {D:ℕ} {U:ℤ}

def deepCell (D:ℕ) (U:ℤ) (z:ℕ→ℤ) (i c x:T) :=
  ∑ j:T,if color z i j=c ∧ readAt z D U i j=x then (1:ℕ) else 0

theorem deep_third (hz:Lip 3 z) (flat:¬Active (root 3 z))
    (B:Shared z c D U) (hd:2≤D) (eq:color z i j=c) (r:T) :
    cross 1 D r z i j.val=deepCell D U z (i+1) c (readAt z D U i j+r)+
      deepCell D U z (i-1) c (readAt z D U i j-r) := by
  rw [Tree.cross,neighbors i]
  have g (l:T) (ne:l≠i):
      (∑ y∈range (3^1),if l≠i ∧ matchAt 3 D 0 r ((put l y:ℤ)-put i j.val)
        (z (put l y)-z (put i j.val)) then 1 else 0)=
        deepCell D U z l c (readAt z D U i j+r*(l-i)) := by
    rw [sum_digits 3 0,deepCell]
    apply sum_congr rfl
    intro t _
    simp only [pow_zero,sum_range_one,put_zero,ne,ne_eq,not_false_eq_true,true_and,
      shared_match hz flat B hd eq]
  rw [g (i+1) (by simp),g (i-1) (by simp)]
  simp [sub_eq_add_neg]

theorem Label.deep_pair (H:Label z) (i t:T) :
    deepCell D U z i (frequent H i) t=oneIf (readAt z D U i (H.A i)) t+oneIf (readAt z D U i (H.B i)) t := by
  rw [deepCell,H.sum i]
  simp [oneIf,H.same,frequent,(H.rare i).symm]

theorem Label.deep_single (H:Label z) (i t:T) :
    deepCell D U z i (single H i) t=oneIf (readAt z D U i (H.C i)) t := by
  rw [deepCell,H.sum i]
  simp [oneIf,H.same,single,H.rare i]

theorem deep_left_match (H:Label z) (hz:Lip 3 z) (flat:¬Active (root 3 z))
    (B:Shared z (frequent H i) D U) (hd:2≤D)
    (p:pair (frequent H) (single H) i) (e:color z i j=frequent H i) (r:T) :
    cross 1 D r z i j.val=col0 (readAt z D U (i+1) (H.A (i+1))) (readAt z D U (i+1) (H.B (i+1)))
      (readAt z D U (i-1) (H.C (i-1))) (readAt z D U i j) r := by
  rw [deep_third hz flat B hd e,p.1,H.deep_pair,←p.1,p.2.1,H.deep_single]
  rfl

theorem deep_right_match (H:Label z) (hz:Lip 3 z) (flat:¬Active (root 3 z))
    (B:Shared z (frequent H i) D U) (hd:2≤D)
    (p:pair (frequent H) (single H) i) (e:color z (i+1) j=frequent H (i+1)) (r:T) :
    cross 1 D r z (i+1) j.val=col1 (readAt z D U i (H.A i)) (readAt z D U i (H.B i))
      (readAt z D U (i-1) (H.C (i-1))) (readAt z D U (i+1) j) r := by
  have v:∀i:T,i+1+1=i-1:=by decide
  rw [deep_third hz flat B hd (e.trans p.1.symm),v i,add_sub_cancel_right,H.deep_pair,p.2.1,H.deep_single]
  rfl

theorem deep_third_limit (H:Label z) (h:Feasible 3 2 (b+3) z) (flat:¬Active (root 3 z))
    (B:Shared z (frequent H i) D U) (hd:2≤D)
    (p:pair (frequent H) (single H) i) (r:T) (ok:r≠0 ∨ D=b) :
    col2 (readAt z D U i (H.A i)) (readAt z D U i (H.B i)) (readAt z D U (i+1) (H.A (i+1)))
      (readAt z D U (i+1) (H.B (i+1))) (readAt z D U (i-1) (H.C (i-1))) r ≤3 := by
  have k:=(H.C (i-1)).val_lt
  have K:(H.C (i-1)).val<3^1:=by simpa using k
  have g:load 2 D r z (put (i-1) (H.C (i-1)).val)≤3^1:=by
    rcases ok with nr|eq
    · exact load_any h.free (put_lt (i-1) K) nr
    exact top_limit h.free (by omega) (put_lt (i-1) K) r
  have v:∀i:T,i-1-1=i+1:=by decide
  rw [load_step h.lip,deep_third h.lip flat B hd (i:=i-1) (j:=H.C (i-1)) p.2.1.symm,
    sub_add_cancel,v i,H.deep_pair,p.1,H.deep_pair] at g
  exact le_trans (Nat.le_add_right _ _) g

#print axioms deep_third_limit
end Torus.Pencil.Trio

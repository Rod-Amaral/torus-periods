import TorusFiveArborDoubleSheet
import TorusFiveArborPivotDet
namespace Torus.Projection.Box.Cycle
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

private theorem flip12 {A B C : Point} (h : Line m n A B C) : Line m n B A C := by
  obtain ⟨i,j,u,v,a,b,c,d⟩ := h
  exact ⟨-i,j-i,u,v,by simpa using a.neg,by simpa using b.neg,
    by simpa [sub_mul] using c.sub a,by simpa [sub_mul] using d.sub b⟩

private theorem flip23 {A B C : Point} (h : Line m n A B C) : Line m n A C B := by
  obtain ⟨i,j,u,v,a,b,c,d⟩ := h
  exact ⟨j,i,u,v,c,d,a,b⟩

private theorem ordered_cap {f : Fin k → Point} :
    Cap m n f ↔ ∀ i j l, i < j → j < l → ¬Line m n (f i) (f j) (f l) := by
  constructor
  · exact fun h i j l hi hj => h i j l hi.ne (hi.trans hj).ne hj.ne
  intro h i j l ij il jl e
  rcases lt_or_gt_of_ne ij with hi|hi
  · rcases lt_or_gt_of_ne jl with hj|hj
    · exact h i j l hi hj e
    · rcases lt_or_gt_of_ne il with hl|hl
      · exact h i l j hl hj (flip23 e)
      · exact h l i j hl hi (flip12 (flip23 e))
  · rcases lt_or_gt_of_ne il with hl|hl
    · exact h j i l hi hl (flip12 e)
    · rcases lt_or_gt_of_ne jl with hj|hj
      · exact h j l i hj hl (flip23 (flip12 e))
      · exact h l j i hj hi (flip12 (flip23 (flip12 e)))

def scan :(h:ℕ) → (ℕ→Bool) → Bool
  | 0,_=>true
  | h+1,g=>g h && scan h g

theorem readScan {g:ℕ→Bool} {x h:ℕ} (H:scan h g) (E:x<h):g x:=by
  induction h with
  | zero=>omega
  | succ h ih=>
    rw [scan,Bool.and_eq_true] at H
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ E) with rfl|K
    · exact H.1
    exact ih H.2 K

def off (m n:ℕ) (A B C:Point):Bool:=
  letI : Decidable (test m n (B.1-A.1) (B.2-A.2) (C.1-A.1) (C.2-A.2)):=by unfold test;infer_instance
  decide (test m n (B.1-A.1) (B.2-A.2) (C.1-A.1) (C.2-A.2))

def check (m n k:ℕ) (g:ℕ→Point):Bool:=
  scan k fun l=>scan l fun j=>scan j fun i=>off m n (g i) (g j) (g l)

theorem certify {g:ℕ→Point} (H:check m n k g):Cap m n (fun i:Fin k=>g i.val):=by
  apply ordered_cap.mpr
  intro i j l I J L
  have P:=readScan (readScan (readScan H l.isLt) (show j.val<l.val from J)) (show i.val<j.val from I)
  let A:=g i.val
  let B:=g j.val
  let C:=g l.val
  let : Decidable (test m n (B.1-A.1) (B.2-A.2) (C.1-A.1) (C.2-A.2)):=by unfold test;infer_instance
  exact excludes (of_decide_eq_true P) (determinant L)

#print axioms certify

end Torus.Projection.Box.Cycle

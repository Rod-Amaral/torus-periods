import TorusFiveArborRectLower
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

variable {R:Root p (p*m)} {F:Play (p*m)→Play n→ℤ} {X Y:Play (p*m)}

noncomputable def branch (R:Root p (p*m)) (F:Play (p*m)→Play n→ℤ)
    (X:Play (p*m)) (j i l:ℕ) (u:Play m) (g:Play n):ℤ:=
  piece R F X j i (grow R l u) g

theorem Span.cut (H:Span (p*m) n F) (R:Root p (p*m)) (hm:0<m) (X:Play (p*m))
    (i:ℕ) (L:l<p):Span m n (fun u y=>F (patch R X (grow R l u) i) y):=by
  induction H with
  | zero=>exact .zero
  | unit A B=>
    by_cases Q:digit p A.2=i
    · by_cases T:digit p A.1=l
      · simp only [atom,patch_hit,ite_eq_left Q,grow_hit R _ _ L,ite_eq_left T]
        exact .unit _ B
      simp only [atom,patch_hit,ite_eq_left Q,grow_hit R _ _ L,ite_eq_right T,zero_mul]
      exact .zero
    simp only [atom,patch_hit,ite_eq_right Q]
    exact (Span.unit (m:=p*m) (n:=n) A B).restrict hm X
  | add _ _ h g=>exact .add h g
  | sub _ _ h g=>exact .sub h g

theorem Span.branch (H:Span (p*m) n F) (R:Root p (p*m)) (hm:0<m) (X:Play (p*m))
    (i j:ℕ) (L:l<p):Span m n (Rect.branch R F X j i l):=by
  unfold Rect.branch piece
  by_cases K:i=j
  · simp only [ite_eq_left K,sub_zero]
    exact H.cut R hm X i L
  simp only [ite_eq_right K]
  exact (H.cut R hm X i L).sub (H.restrict hm X)

theorem Anchor.branch (K:Anchor R F X j) (P:Positive F) (i l:ℕ):
    Positive (Rect.branch R F X j i l):=fun _ _=>K.ok P i _ _

theorem Anchor.le (K:Anchor R F X j) (P:Positive F) (H:Span (p*m) n F) (I:i<p)
    (Y:Play (p*m)) (g:Play n):piece R F X j i Y g≤F Y g:=by
  exact le_trans (single_le_sum (f:=fun i=>piece R F X j i Y g)
    (fun t _=>K.ok P t _ _) (mem_range.mpr I)) (K.sum H Y g).le

theorem Anchor.cost (K:Anchor R F X j) (P:Positive F) (H:Span (p*m) n F) (I:i<p)
    (L:l<p):mass (Rect.branch R F X j i l)≤mass F:=by
  let G:=fun x:ℕ=>l+p*x
  have B:Set.InjOn G (range m):=by
    intro x _ y _ V
    exact Nat.eq_of_mul_eq_mul_left R.pos (Nat.add_left_cancel V)
  have D:(range m).image G⊆range (p*m):=by
    intro y Y
    obtain ⟨x,W,rfl⟩:=mem_image.mp Y
    have Q:=Nat.mul_le_mul_left p (Nat.succ_le_of_lt (mem_range.mp W))
    rw [Nat.mul_succ] at Q
    exact mem_range.mpr (by unfold G;omega)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg D
    (f:=fun t:ℕ=>row F (fixed (p*m) t)) (fun _ _ _=>P.row _))
  rw [sum_image B]
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  unfold Rect.branch G
  rw [grow_fixed]
  exact K.le P H I _ _

end Rect

end Torus.Projection.Energy.Fill

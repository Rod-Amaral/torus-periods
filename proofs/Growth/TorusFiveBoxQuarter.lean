import TorusFiveBoxSplit
namespace Torus.Refine
open Digits Interleave
variable {a b d m n k p q t j r l x y z:ℕ} {u v w:ℤ}


theorem Near.flip (h:Near m b d x y) : Near m b d y x:=⟨h.room.symm,h.same.symm⟩
theorem Near.join (h:Near m b d x y) (f:Near m b d x z) : Near m b d y z:=
  ⟨h.room.symm.trans f.room,h.same.symm.trans f.same⟩

def paint (m b x:ℕ) := zig (index m b 4 x)

theorem paint_turn (h:Near m b d x y) (f:Near m b d y z)
    (s:index m b 4 x < index m b 4 y) (t:index m b 4 y < index m b 4 z) :
    area x y z (paint m b x) (paint m b y) (paint m b z)≠0:=by
  apply turn (h.before (by decide) s) (f.before (by decide) t)
  exact_mod_cast wiggle s t (Nat.mod_lt _ (by decide))

theorem same_paint (h:Near m b d x y) (f:Near m b d x z)
    (A:area x y z (paint m b x) (paint m b y) (paint m b z)=0) :
    paint m b x=paint m b y ∨ paint m b x=paint m b z ∨ paint m b y=paint m b z:=by
  let i:=index m b 4
  have v: i x=i y ∨ i x=i z ∨ i y=i z ∨
      (i x < i y ∧ i y < i z) ∨
      (i x < i z ∧ i z < i y) ∨
      (i y < i x ∧ i x < i z) ∨
      (i y < i z ∧ i z < i x) ∨
      (i z < i x ∧ i x < i y) ∨
      (i z < i y ∧ i y < i x) := by omega
  rcases v with v|v|v|v|v|v|v|v|v
  · exact Or.inl (congrArg zig v)
  · exact Or.inr (Or.inl (congrArg zig v))
  · exact Or.inr (Or.inr (congrArg zig v))
  · exfalso
    apply paint_turn h (h.join f) v.1 v.2
    unfold area at *
    linear_combination A
  · exfalso
    apply paint_turn f (f.join h) v.1 v.2
    unfold area at *
    linear_combination -A
  · exfalso
    apply paint_turn h.flip f v.1 v.2
    unfold area at *
    linear_combination -A
  · exfalso
    apply paint_turn (h.join f) f.flip v.1 v.2
    unfold area at *
    linear_combination A
  · exfalso
    apply paint_turn f.flip h v.1 v.2
    unfold area at *
    linear_combination A
  · exfalso
    apply paint_turn (f.join h) h.flip v.1 v.2
    unfold area at *
    linear_combination -A

theorem quarter (hm:0<m) (hb:3≤b) (later:Clear m (b*4) 1 n) : Clear m b 1 (n+1) := by
  have I (x:ℕ) : index m b 4 x <4 := Nat.mod_lt _ (by decide)
  apply grow hm (by omega:0<b) (by decide) (Nat.coprime_one_left m) (paint m b) _ _ later
  · intro x
    unfold paint zig
    omega
  intro x y z xy xz yz v w A
  obtain ⟨i,j⟩ := zero_pair xy xz yz A (by exact_mod_cast same_paint v w A)
  have f :paint m b x=paint m b y:=by exact_mod_cast i
  have g :paint m b x=paint m b z:=by exact_mod_cast j
  exact ⟨f,g,v.extend (by decide) (zig_lock (I _) (I _) f),
    w.extend (by decide) (zig_lock (I _) (I _) g)⟩

theorem repeated (hm:0<m) (later:Clear m (4^(k+1)) 1 n) : Clear m 1 1 (n+k+2) := by
  have h : ∀ t r:ℕ, Clear m (4^(t+1)) 1 r → Clear m 4 1 (r+t) := by
    intro t
    induction t with
    | zero => intro r s; simpa using s
    | succ t ih =>
      intro r s
      rw [pow_succ] at s
      have lo:3≤4^(t+1):=le_trans (by decide:3≤4^1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      rw [show r+t.succ=r+1+t by omega]
      exact ih _ (quarter hm lo s)
  exact halve hm (by decide) (halve hm (by decide) (h k n later))

#print axioms repeated
end Torus.Refine

import TorusPencilHeight
import TorusTreeDescent

/-! What a graph at height p^(2a+1) must do in each direction. -/
namespace Torus.Pencil
open Finset Torus.Tree
variable {p a : ℕ} [Fact p.Prime] {z : ℕ → ℤ}

structure Critical (p a : ℕ) (z : ℕ → ℤ) : Prop where
  lip : Lip p z
  free : Free p a (p^(2*a+1)) z

theorem not_quiet (ho : 2 < p) (h : Critical p (a+2) z) :
    ¬Quiet p (a+2) z := by
  intro q
  let w := Torus.Tree.cut p (a+2) z
  apply no_graph ho (z:=w) (a:=a)
  refine ⟨cut_lip h.lip q,?_⟩
  intro x hx y hy u hu xy xu yu
  rintro ⟨r,s,l,t,rx,ry,sx,sy⟩
  have ver (v : ℕ) (hv : v < p^(a+2)) (b : ℤ)
      (e : (p:ℤ)*w v-p*w x ≡ b*t [ZMOD (p^(2*(a+2)):ℕ)]) :
      (p:ℤ)*z v-p*z x ≡ b*(p*t) [ZMOD (p^(2*(a+2)+1):ℕ)] := by
    rw [← mul_sub] at e
    rw [← mul_sub,cut_diff h.lip q hx hv,pow_succ',Nat.cast_mul,mul_left_comm b]
    exact e.mul_left'
  exact h.free _ hx _ hy _ hu xy xu yu ⟨r,s,l,p*t,rx,ver _ hy _ ry,sx,ver _ hu _ sy⟩

theorem fill (ho : 2 < p) (h : Critical p (a+2) z) {r : ZMod p} (hr : r ≠ 0) :
    ∃ x < p^(a+2), load (a+2) 0 r z x = p^(a+1) := by
  by_contra! hn
  apply not_quiet ho h
  apply spare h.lip (limited h.free) hr
  intro x hx
  exact lt_of_le_of_ne (load_any h.free hx hr) (hn x hx)

def nextGraph (p a : ℕ) (z : ℕ → ℤ) (i : ZMod p) :=
  Torus.Tree.cut p a (child z i)

theorem reduce (h : Critical p (a+1) z) (i : ZMod p) (q : Quiet p a (child z i)) :
    Critical p a (nextGraph p a z i) := by
  have hc : Lip p (child z i) := Lip.sub h.lip i
  let w := nextGraph p a z i
  refine ⟨cut_lip hc q,?_⟩
  intro x hx y hy u hu xy xu yu
  rintro ⟨r,s,l,t,rx,ry,sx,sy⟩
  have inj : Function.Injective (put i) := by
    intro x y he
    simpa only [put_div] using congrArg (fun n => n / p) he
  apply h.free _ (put_lt i hx) _ (put_lt i hy) _ (put_lt i hu) (inj.ne xy) (inj.ne xu) (inj.ne yu)
  have hor (v : ℕ) (b : ℤ)
      (e : (v:ℤ)-x ≡ b*l [ZMOD (p^a:ℕ)]) :
      (put i v:ℤ)-put i x ≡ b*(p*l) [ZMOD (p^(a+1):ℕ)] := by
    rw [dx,pow_succ' p a,Nat.cast_mul,mul_left_comm b]
    exact e.mul_left'
  have ver (v : ℕ) (hv : v < p^a) (b : ℤ)
      (e : (p:ℤ)*w v-p*w x ≡ b*t [ZMOD (p^(2*a+1):ℕ)]) :
      (p:ℤ)*z (put i v)-p*z (put i x) ≡ b*(p^2*t) [ZMOD (p^(2*(a+1)+1):ℕ)] := by
    rw [← mul_sub] at e
    rw [← mul_sub,dy h.lip,cut_diff hc q hx hv,
      show 2*(a+1)+1=2+(2*a+1) by omega,pow_add,Nat.cast_mul,Nat.cast_pow,
      ← mul_assoc (p:ℤ) p,← sq,mul_left_comm b]
    exact e.mul_left'
  exact ⟨r,s,p*l,p^2*t,hor _ _ rx,ver _ hy _ ry,hor _ _ sx,ver _ hu _ sy⟩

theorem branches (h : Critical p (a+1) z) (act : Active (root p z)) (i : ZMod p) :
    Critical p a (nextGraph p a z i) :=
  reduce h i (no_second h.lip h.free act i)

#print axioms fill
#print axioms branches
end Torus.Pencil

import TorusFiveBoxArea
namespace Torus.Refine
open Digits Interleave
variable {a b d m n k p q t j r l x y z:ℕ} {u v w:ℤ}


def Clear (m b d n:ℕ) : Prop :=
  ∃ f : ℕ → ℤ, ∀ {x y z:ℕ}, x<m → y<m → z<m → x≠y → x≠z → y≠z →
    Near m b d x y → Near m b d x z →
    ¬Flat (↑m) ((m:ℤ)^n) (x,f x) (y,f y) (z,f z)

theorem done_box (hm:0<m) (hb:0<b) (stop:m≤b*d) : Clear m b d n :=
  ⟨fun _ => 0,fun _ _ _ xy _ _ h _ => (xy (h.unique hm hb stop)).elim⟩

theorem grow (hm:0<m) (hb:0<b) (hd:0<d) (co:Nat.Coprime d m)
    (g:ℕ → ℕ) (bound:∀ x, g x ≤ b*d)
    (project:∀ {x y z:ℕ}, x≠y → x≠z → y≠z → Near m b d x y → Near m b d x z →
      area x y z (g x) (g y) (g z)=0 →
      g x=g y ∧ g x=g z ∧ Near m a k x y ∧ Near m a k x z)
    (later:Clear m a k n) : Clear m b d (n+1) := by
  obtain ⟨f,safe⟩:=later
  refine ⟨fun i => (g i:ℤ)+m*f i,?_⟩
  intro x y z hx hy hz xy xz yz v w L
  have B (i:ℕ):(g i:ℤ) ≤ (b:ℤ)*d:=by exact_mod_cast bound i
  have bad : Flat (↑m) ((m:ℤ)^(n+1)) (component m x (g x) (f x))
    (component m y (g y) (f y)) (component m z (g z) (f z)):=L
  have det := exact_area hm hb hd co v w (by positivity) (by positivity) (by positivity)
    (B x) (B y) (B z) (take_digit bad)
  obtain ⟨i,j,e,l⟩ := project xy xz yz v w det
  exact safe hx hy hz xy xz yz e l (strip_digit hm bad (by rw [i]) (by rw [j]))

theorem zero_pair (xy:x≠y) (xz:x≠z) (yz:y≠z) (A:area x y z u v w=0)
    (pair:u=v ∨ u=w ∨ v=w) : u=v ∧ u=w := by
  have a:(y:ℤ)-x≠0:=by omega
  have b:(z:ℤ)-x≠0:=by omega
  have c:(y:ℤ)-z≠0:=by omega
  unfold area at A
  rcases pair with rfl|rfl|rfl
  · rw [sub_self,zero_mul,sub_zero] at A
    exact ⟨rfl,(sub_eq_zero.mp ((mul_eq_zero.mp A).resolve_left a)).symm⟩
  · rw [sub_self,mul_zero,zero_sub,neg_eq_zero] at A
    exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp A).resolve_right b)).symm,rfl⟩
  have E: ((y:ℤ)-z)*(v-u)=0:=by linear_combination A
  exact ⟨(sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left c)).symm,
    (sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left c)).symm⟩

#print axioms grow
#print axioms zero_pair
end Torus.Refine

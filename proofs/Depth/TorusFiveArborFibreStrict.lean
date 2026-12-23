import TorusFiveArborFibreUnique
namespace Torus.Pencil.Arbor.Depth.Fibre
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {p a d b x y k n t u m j q r e v w : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {i l h ρ σ : ZMod p}
variable {U V:Finset ℕ}
local notation "F" => ZMod p
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem strict (H:Free p (m+k) n z) (R:(q:F)≠0) (S:U⊆range (p^m))
    (L:∀y∈U,fits p m d q ((y:ℤ)-x) (z y-z x))
    (T:∀y∈U,Flat p m k d z y) (X:x<p^m) (N:x∉U):U.card≤1:=by
  let g:ℕ×ℕ→ℕ:=fun w=>w.1+p^m*w.2
  let B:=U ×ˢ range (p^k)
  have P:0<p^m:=Nat.pow_pos (prime p).pos
  have I:Set.InjOn g ↑B:=by
    rintro ⟨y,a⟩ Y ⟨u,b⟩ V E
    have X:=mem_range.mp (S (mem_product.mp Y).1)
    have W:=mem_range.mp (S (mem_product.mp V).1)
    change y+p^m*a=u+p^m*b at E
    have D:=congrArg (fun w:ℕ=>w%p^m) E
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt X,Nat.mod_eq_of_lt W] at D
    subst u
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left P (Nat.add_left_cancel E))
  have V:B.image g⊆range (p^(m+k)):=by
    intro w W
    obtain ⟨⟨y,a⟩,Y,rfl⟩:=mem_image.mp W
    obtain ⟨Y,A⟩:=mem_product.mp Y
    have E:=Nat.mul_le_mul_left (p^m) (show a+1≤p^k from mem_range.mp A)
    rw [Nat.mul_add,Nat.mul_one] at E
    refine mem_range.mpr ?_
    change y+p^m*a<p^(m+k)
    rw [pow_add]
    have :=mem_range.mp (S Y)
    omega
  have Q (w:ℕ) (W:w∈B.image g):(p:ℤ)^(m+d) ∣ residual p d q z w-residual p d q z x:=by
    obtain ⟨⟨y,a⟩,Y,rfl⟩:=mem_image.mp W
    obtain ⟨Y,A⟩:=mem_product.mp Y
    have D:=(T y Y) a (mem_range.mp A)
    have K:=align.mp (L y Y)
    rw [←sub_add_sub_cancel _ (residual p d q z y)]
    refine dvd_add ?_ K
    rw [residual,residual,sub_sub_sub_comm]
    refine dvd_sub D ?_
    change (p:ℤ)^(m+d) ∣ (p:ℤ)^d*q*↑(y+p^m*a)-(p:ℤ)^d*q*y
    rw [←mul_sub,Nat.cast_add,add_sub_cancel_left,Nat.cast_mul,Nat.cast_pow,pow_add]
    exact ⟨(q:ℤ)*a,by ring⟩
  have A:x∉B.image g:=by
    intro M
    obtain ⟨⟨y,a⟩,Y,E⟩:=mem_image.mp M
    have L:=(mem_product.mp Y).1
    have W:=mem_range.mp (S L)
    change y+p^m*a=x at E
    have D:=congrArg (fun w:ℕ=>w%p^m) E
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt W,Nat.mod_eq_of_lt X] at D
    exact N (D ▸ L)
  have Z:=capacity (U:=insert x (B.image g)) (x:=x) (d:=d) H R
    (insert_subset (mem_range.mpr (X.trans_le (Nat.pow_le_pow_right (prime p).pos
      (Nat.le_add_right m k)))) V) (by
        intro w W
        rcases mem_insert.mp W with rfl|C
        · simp
        exact Q _ C)
  rw [card_insert_of_notMem A,card_image_of_injOn I,card_product,card_range] at Z
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right Z)

theorem pair (H:Free p (m+k) n z) (R:(q:F)≠0) (X:x<p^m) (Y:y<p^m) (V:v<p^m)
    (N:x≠y) (M:x≠v) (B:Flat p m k d z y) (C:Flat p m k d z v)
    (L:fits p m d q ((y:ℤ)-x) (z y-z x))
    (W:fits p m d q ((v:ℤ)-x) (z v-z x)):y=v:=by
  have K:=strict (U:={y,v}) (d:=d) (x:=x) H R (by
    intro w J
    rcases (show w=y ∨ w=v by simpa using J) with rfl|rfl <;> exact mem_range.mpr (by assumption))
    (by intro w J;rcases (show w=y ∨ w=v by simpa using J) with rfl|rfl <;> assumption)
    (by intro w J;rcases (show w=y ∨ w=v by simpa using J) with rfl|rfl <;> assumption) X
    (by simp [N,M])
  exact card_le_one.mp K y (by simp) v (by simp)

end Torus.Pencil.Arbor.Depth.Fibre

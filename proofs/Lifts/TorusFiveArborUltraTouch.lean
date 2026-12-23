import TorusFiveArborUltraOrder
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

namespace Threshold
variable {X Y:ι→ι→ℕ} {c:ι→ℕ} {x y a b:ι}


variable {p m d h j:ℕ} {F G:ι→ℤ}


theorem transfer (P:Perfect R E) (V:∀u∈E,∀v∈E,u≠v → (R u v ↔ A u v)) :
    Perfect A E := by
  intro w k N B
  have K:Bound R E w k:=fun S L C=>B S L fun u U v Y D=>
    (V _ (L U) _ (L Y) D).mp (C u U v Y D)
  obtain ⟨T,L,C,H⟩:=P _ _ N K
  refine ⟨T,L,fun u U v Y D Z=>C _ U _ Y D ((V _ (L U) _ (L Y) D).mpr Z),?_⟩
  intro S Q W D
  exact H S Q (fun u U v Y F=>(V _ (Q U) _ (Q Y) F).mpr (W _ U _ Y F)) D

theorem touch_perfect (p m:ℕ) (F G:ι→ℤ) (c:ι→ℕ) (E:Finset ι) :
    Perfect (Touch p m F G c) E :=by
  let d:=E.sup c
  let e:=fun i=>min (c i) d
  have H (u):e u≤d:=min_le_right _ _
  have K:Perfect (Touch p m F G e) E:=by
    rw [touch H]
    apply perfect (depth_tree _ _ _) (depth_tree _ _ _)
    intro i _
    rw [Conflict,depth_top,depth_top,max_self]
    exact Nat.add_le_add_left (H i) _
  have U (u) (I:u∈E):e u=c u:=min_eq_left (le_sup I)
  apply transfer K
  intro i I j J _
  simp only [Touch,U _ I,U _ J]

open Torus.Compression.Pivot.Rows Torus.Chain Torus.Chain.Divide
variable {z:ℕ→ℤ} {e:ℕ→ℕ} {l r:ℕ}

theorem agrees (L:l<p^m) (R:r<p^m) (N:l≠r):
    Touch p m (fun u:ℕ=>(u:ℤ)) z e l r ↔ Clash p m z e l r :=by
  have D:¬(p:ℤ)^m∣(r:ℤ)-l:=fun H=>N ((Torus.Digits.mod_nat.mp H).eq_of_lt_of_lt L R)
  obtain ⟨i,I,J⟩:=order_below D
  constructor
  · intro K
    have B:=K _ I.le J.1
    exact ⟨fun Q=>Q _ I J ((pow_dvd_pow _ (Nat.add_le_add_left (le_max_left _ _) i)).trans B),
      fun Q=>Q _ I J ((pow_dvd_pow _ (Nat.add_le_add_left (le_max_right _ _) i)).trans B)⟩
  rintro ⟨X,Y⟩ j _ C
  have ji:j≤ i:=by
    by_contra! h
    exact J.2 ((pow_dvd_pow _ h).trans C)
  have V (t:ℕ) (W:¬Fast p m t z l r):(p:ℤ)^(i+t)∣z r-z l:=by
    by_contra H
    apply W
    intro b _ F
    rwa [Torus.Tree.exact_unique F J]
  apply dvd_trans (pow_dvd_pow (p:ℤ) (Nat.add_le_add_right ji (max (e l) (e r))))
  rcases le_total (e l) (e r) with H|H
  · rw [max_eq_right H];exact V _ Y
  rw [max_eq_left H];exact V _ X

theorem clash_perfect {T:Finset ℕ} (H:T⊆range (p^m)) :
    Perfect (Clash p m z e) T :=
  transfer (touch_perfect p m (fun u:ℕ=>(u:ℤ)) z e T)
    (fun _ I _ J N=>agrees (mem_range.mp (H I)) (mem_range.mp (H J)) N)

end Threshold

end Torus.Decomposition

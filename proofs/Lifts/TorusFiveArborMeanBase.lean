import TorusFiveArborMeanGroups
namespace Torus.Compression.Repair.Prune
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain Torus.Chain.Divide
open Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority
open Torus.Compression.Pivot.Majority.Rays
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {i j l:ι}
variable {R T U V X Y W:ℤ} {z w:ℕ→ℤ} {e t:ℕ} {σ:ι→κ}

namespace Switch
variable {x y o i₀ j₀ v u:ℕ} {S A₁ B₁:ℤ} {π:ℕ→ℕ}

namespace View

namespace Mean
open scoped Pointwise
variable {A₀ B₀ C₀:Finset (ZMod p)} {q u₁ v₁ t₁:ZMod p} {i₁ j₁:ℕ}

open Torus.Decomposition
variable {F G:ℕ→ZMod p} {C₁ C₂ C₃:ZMod p}

theorem across_iff (P:Low p a d z w):Across p a d w ↔ Fold p a d z w Clear:=by
  refine ⟨grouped P,?_⟩
  intro F i X j Y l Z I J K S M N
  obtain ⟨e,E,G⟩:=order_below I
  by_cases T:Same p e i l
  · exact outside_row F ⟨X,Y,Z,I,J,K,E,G,T,P.base X Y M,P.base X Z N⟩ M N
  obtain ⟨r,R,V⟩:=order_below T
  exact outside_row F ⟨X,Z,Y,J,I,mt Same.symm K,R.trans E,V,(pow_dvd_pow _ R.le).trans G.1,
    P.base X Z N,P.base X Y M⟩ N M

theorem centers_required (O:2<p) (P:Low p a d z w) (H:Across p a d w):Fold p a d z w Rules:=by
  intro x y o e S D
  exact rules O ⟨_,in_terms D.left _ _ _ _ _⟩ ⟨_,in_terms D.mid _ _ _ _ _⟩
    ⟨_,in_terms D.right _ _ _ _ _⟩ (grouped P H _ _ _ _ _ D)

theorem centers_iff (P:Low 3 a d z w):Across 3 a d w ↔ Fold 3 a d z w Rules:=by
  refine ⟨centers_required (by decide) P,?_⟩
  intro F
  apply (across_iff P).mpr
  intro x y o e S D
  exact (at_three ⟨_,in_terms D.left _ _ _ _ _⟩ ⟨_,in_terms D.mid _ _ _ _ _⟩
    ⟨_,in_terms D.right _ _ _ _ _⟩).mpr (F _ _ _ _ _ D)

def Base (p a d:ℕ) (z:ℕ→ℤ):Prop:=
  ∀x<p^(a+1),∀y<p^(a+1),∀o<p^(a+1),x≠y → x≠o → y≠o →
    Line (p^(a+1)) (p^(a+1+d)) (pt p z x) (pt p z y) (pt p z o) →
      ¬Fast p (a+1) d z x y

omit [Fact p.Prime] in
theorem basic (D:0<d) (H:Obstruction p (a+1) z (fun _=>d-1)):Base p a d z:=by
  intro i X j Y l Z I J K L
  have B:=H _ X _ Y _ Z I J K (d-1) le_rfl le_rfl le_rfl
    (by rwa [Nat.sub_add_cancel D])
  rw [Nat.sub_add_cancel D] at B
  exact B.1

theorem forced (P:Low p a d z w) (H:Feasible p (a+1) n w):Base p a d z:=by
  intro x X y Y o Z I J K L
  have V:=Screen.reverse P
  have F (i:ℕ):(pt p w i).1≡(pt p z i).1 [ZMOD (p^(a+1):ℕ)]:=Int.ModEq.refl _
  have B:=line_congr (F x).symm (V.place X) (F y).symm (V.place Y) (F o).symm (V.place Z) L
  have R:¬Gap p (a+1) d (pt p w x) (pt p w y):=by
    rcases farOr p (a+1) (pt p w x) (pt p w y) (pt p w o) with ⟨e,M,E⟩|⟨e,M,E⟩|⟨U,_⟩
    · exact (heavy E B (by by_contra G;exact H.free _ X _ Y _ Z I J K (E.persist B G n))).1
    · exact (heavy E (Repair.swap B) (by by_contra G;exact H.free _ X _ Z _ Y J I K.symm (E.persist (Repair.swap B) G n))).2
    exact (I ((mod_nat.mp U).eq_of_lt_of_lt X Y)).elim
  obtain ⟨e,E,U⟩:=order_below (show ¬(p:ℤ)^(a+1)∣(y:ℤ)-x from
    fun G=>I ((mod_nat.mp G).eq_of_lt_of_lt X Y))
  intro T
  apply R
  refine ⟨e,E,U.1,?_⟩
  simp only [Tree.pt,←mul_sub,pow_succ',Int.mul_dvd_mul_iff_left
    (Int.natCast_ne_zero.mpr (prime p).ne_zero)]
  intro G
  exact T _ E U ((((P _ Y).sub (P _ X)).of_dvd (pow_dvd_pow _ (by omega:e+d≤a+d))).dvd_iff.mp G)

end Mean

end View

end Switch

end Torus.Compression.Repair.Prune

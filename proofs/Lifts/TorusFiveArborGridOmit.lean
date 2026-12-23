import TorusFiveArborGridRaw
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

namespace Three
variable {F:ℕ→ZMod 3→ZMod 3} {A B C I J:ZMod 3}

namespace Grid
variable {Y:ℕ→ZMod 3} {D E R S₁ T₁ W:ZMod 3}

open Torus.Compression.SectionLine Torus.Compression.SquareNine
variable {g:ℕ→ℤ} {q:ℕ} {ι:Type} {G:ι→Point}

theorem in_section (P:0<a) (Q:0<b) (H:Cap (a*3^(m+2)) (b*3^(m+2)) G) (X Y:ℤ):
    ∃u<(3^(m+2):ℕ),∀i:ι,(G i).1≡X+a*u [ZMOD (a*3^(m+2):ℕ)] → ¬(G i).2≡Y [ZMOD b]:=by
  by_contra! R
  let q:=3^(m+2)
  obtain ⟨i₀,_⟩:=R 0 (by positivity)
  have pick (x:ℕ):∃i:ι,∃v:ℤ,x<q →
      (G i).1≡X+a*x [ZMOD (a*q:ℕ)] ∧ (G i).2=Y+b*v:=by
    by_cases U:x<q
    · obtain ⟨i,I,J⟩:=R x U
      obtain ⟨v,V⟩:=Int.modEq_iff_dvd.mp J.symm
      exact ⟨i,v,fun _=>⟨I,by linear_combination V⟩⟩
    exact ⟨i₀,0,fun V=>False.elim (U V)⟩
  choose e g B using pick
  have E {i j:ℕ} (I:i<q) (J:j<q) (D:i≠j):e i≠e j:=by
    intro W
    have T:=(B i I).1
    rw [W] at T
    have K:=T.symm.trans (B j J).1
    rw [Int.modEq_iff_dvd,add_sub_add_left_eq_sub,←mul_sub,Int.natCast_mul,
      Int.mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr P.ne'),←Int.modEq_iff_dvd,
      Int.natCast_modEq_iff] at K
    exact D (K.eq_of_lt_of_lt I J)
  let f:=fun u:ℕ=>place a b 0 X Y (u,g u)
  have A (u:ℕ) (U:u<q):(f u).1≡(G (e u)).1 [ZMOD (a*q:ℕ)]:=by
    simpa [f,Torus.Compression.SectionLine.place] using (B u U).1.symm
  have D (u:ℕ) (U:u<q):(f u).2≡(G (e u)).2 [ZMOD (b*q:ℕ)]:=by
    simp [f,Torus.Compression.SectionLine.place,(B u U).2]
  apply impossible (g:=g) (m:=m)
  intro i I j J k K ij ik jk L
  apply H _ _ _ (E I J ij) (E I K ik) (E J K jk)
  have T:Line (a*q) (b*q) (f i) (f j) (f k):=
    (on_line P Q (by simp : ((a*q:ℕ):ℤ)∣(0:ℤ)*q)).mpr L
  exact line_congr (A i I) (D i I) (A j J) (D j J) (A k K) (D k K) T

theorem omitted (H:Cap (3^(m+2)) (3^(m+2)) G):
    ∃u<(3^(m+2):ℕ),∀i:ι,¬(G i).1≡u [ZMOD (3^(m+2):ℕ)]:=by
  obtain ⟨u,U,T⟩:=in_section (a:=1) (b:=1) (m:=m) (by decide) (by decide)
    (by simpa using H : Cap (1*3^(m+2)) (1*3^(m+2)) G) 0 0
  exact ⟨u,U,fun i V=>T i (by simpa using V) (by simp [Int.modEq_iff_dvd])⟩

end Grid

end Three

end Last

end Torus.Chain.Canopy

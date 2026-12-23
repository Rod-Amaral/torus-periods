import TorusFiveArborAtriumOpening
namespace Torus.Pencil.Arbor.Depth.Atrium
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
open Torus.Pencil.Arbor.Depth.Trine
open Torus.Pencil.Arbor.Depth.Halves
variable {p s : ℕ} [Fact p.Prime] {U : Finset ℕ}
open Torus.Pencil.Arbor.Depth.Sector
variable {w w' q' : ℕ}
variable {e h h' o:ZMod 3}
open Torus.Pencil.Arbor.Depth.Canopy
open Torus.PrimeBudget
variable {R : ℕ}
variable {u₁ u₂ : ℕ}
open Torus.Pencil.Arbor.Depth.Reserve
open Torus.Pencil.Arbor.Depth.BranchRay.Scaled
open Torus.Pencil.Arbor.Depth.BranchRay.Groups
variable {I J L P R₀ S U₀ V W Y:ZMod 3}
open Torus.Chain.Canopy.Last
variable {u₀ v₀ c₀ t₀ b₀ p₀:ℤ}
variable {E₀:F→F}
variable {I₀ J₀ L₀:ℤ}
open Torus.Pencil.Arbor.Depth.BranchRay.Pure
variable {v₁:ℕ→ℤ}
variable {α β κ ι:F}
open Torus.Pencil.Arbor.Depth.BranchRay.Apex
open Torus.Pencil.Arbor.Depth.Bower
variable {C₀ C₁ : F}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open Torus.Pencil.Arbor.Depth.BranchRay

-- Adapted from TorusFiveArborBranchRayApexSeparate for a row with two exterior colors.
theorem WindowA.partial (G:WindowA z f A B i l x) (Y:y<3^2) (W:w<3^2) (q:ℕ):
    fits 3 2 3 q ((put i (put h w):ℤ)-put i (put h y))
      (z (put i (put h w))-z (put i (put h y))):=by
  rw [fits,Int.modEq_iff_dvd,dx,dx,dy G.node.good.lip]
  apply dvd_sub
  · rw [show 2+3=3+2 by decide,pow_add _ 3 2,mul_assoc,pow_two,←mul_assoc (↑(3:ℕ):ℤ)]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  rw [show 2+3=4+1 by decide,pow_succ']
  exact mul_dvd_mul_left _ (G.constant _ (put_lt h Y) _ (put_lt h W))

theorem WindowA.full (G:WindowA z f A B i l x) (Y:y<3^2) (W:w<3^2)
    (P:fits 3 3 2 q ((put h w:ℤ)-put h y)
      (BranchRay.Apex.lower z i (put h w)-BranchRay.Apex.lower z i (put h y))):
    fits 3 4 3 q ((put i (put h w):ℤ)-put i (put h y))
      (z (put i (put h w))-z (put i (put h y))):=by
  rw [fits,dx,G.diff (put_lt (a:=2) h Y) (put_lt (a:=2) h W)]
  convert (Int.ModEq.mul_left' P (c:=9)) using 1 <;> ring

theorem WindowA.separation (G:WindowA z f A B i l x) (R:r≠0) (E:A-B=r*(i-l)) (h:F):
    ∃q:ℕ,(q:F)=r ∧ Separate (BranchRay.Apex.lower z i) h q:=by
  have K (u:ℕ) (U:u<3^2):=aim G.node.tint (I:=i) (L:=l)
    (put_lt h U) G.ext (G.all _ (put_lt h U)) G.opp E G.ne
  obtain ⟨q,_,Q,T⟩:=Sector.extend (K 0 (by decide)).1 (K 0 (by decide)).2 (by decide:0<2)
  refine ⟨q,Q,?_⟩
  intro u U v Y P
  obtain ⟨q',_,Q',L⟩:=Sector.extend (K u U).1 (K u U).2 (by decide:0<4)
  have Z:fits 3 2 3 q ((put i (put h u):ℤ)-put l x) (z (put i (put h u))-z (put l x)):=by
    simpa only [fits,←mul_add,sub_add_sub_cancel] using
      Int.ModEq.add (G.partial (h:=h) (by decide:0<3^2) U q) T
  have H:=precise (K u U).1 Z (trim L (by decide:2≤4))
  have C:(3:ℤ)^2∣(put i (put h v):ℤ)-put i (put h u):=by
    rw [dx,dx,pow_two,←mul_assoc]
    exact dvd_mul_right _ _
  have M:=change_slope (j:=2) (s:=2) C (G.full U Y P) H
  have B₁:fits 3 4 3 q' ((put i (put h v):ℤ)-put l x)
      (z (put i (put h v))-z (put l x)):=by
    simpa only [fits,←mul_add,sub_add_sub_cancel] using Int.ModEq.add M L
  have B₂:=Torus.Pencil.unique (d:=3) G.node.good.free (put_lt l G.ext)
    (t:=q') (by rw [Q'];exact R)
  have N (u:ℕ) (U:u<3^2):put l x≠put i (put h u):=by
    intro W
    exact (K u U).1.2 (by rw [W,sub_self];exact dvd_zero _)
  rw [←card_filter] at B₂
  apply put_injective h
  apply put_injective i
  apply card_le_one.mp B₂
  · exact mem_filter.mpr ⟨mem_range.mpr (put_lt i (put_lt h Y)),N _ Y,B₁⟩
  exact mem_filter.mpr ⟨mem_range.mpr (put_lt i (put_lt h U)),N _ U,L⟩


-- Adapted from TorusFiveArborBranchRayApexNoShift for a row with two exterior colors.
theorem WindowA.impossible (G:WindowA z f A B i l x):False:=by
  let r:=(A-B)/(i-l)
  have R:r≠0:=div_ne_zero (sub_ne_zero.mpr G.node.ne) (sub_ne_zero.mpr G.ne.symm)
  have E:A-B=r*(i-l):=(div_mul_cancel₀ _ (sub_ne_zero.mpr G.ne.symm)).symm
  have H:=G.surface R E
  obtain ⟨a,b,e,D⟩:=classify H 0
  have J:=unequal H D
  obtain ⟨q,Q,S⟩:=G.separation R E 0
  let t:=(a-b)/r
  have K:t≠0:=div_ne_zero (sub_ne_zero.mpr J) R
  let M:=main 0 e
  let Z:=lone 0 e
  let v:=BranchRay.Apex.lower z i
  have W (j k:F) (P:k-j=t):v M-v (Z 0) ≡
      ↑(3:ℕ)^2*(q:ℤ)*((Z k:ℤ)-Z j) [ZMOD (243:ℤ)]:=by
    apply Int.ModEq.trans _ (virtual H S D J (by rw [Q];exact R) (h:=k) (e:=j)
      (by rw [P,Q];exact (mul_div_cancel₀ _ R).symm))
    rw [Int.modEq_iff_dvd,sub_sub_sub_cancel_left]
    exact lone_constant H D 0 j
  obtain ⟨h,o,_,_,_,A₁,A₂,A₃⟩:=turn t K
  have D₁:=((W 0 h A₁).add (W h o A₂)).add (W o 0 A₃)
  rw [←mul_add,←mul_add,
    show (Z h:ℤ)-Z 0+((Z o:ℤ)-Z h)+((Z 0:ℤ)-Z o)=0 by ring,mul_zero,
    Int.modEq_zero_iff_dvd] at D₁
  have J₁:(3:ℤ)^4∣v M-v (Z 0):=by norm_num;omega
  apply J
  rw [←D.major,←D.alone 0]
  exact z_tint ((pow_dvd_pow _ (by decide:3≤4)).trans J₁) J₁

end Torus.Pencil.Arbor.Depth.Atrium

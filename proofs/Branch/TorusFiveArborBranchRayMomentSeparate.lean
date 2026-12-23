import TorusFiveArborBranchRayMomentPolynomial
namespace Torus.Pencil.Arbor.Depth.BranchRay.Moment
open Finset Torus.Tree Torus.Square
open scoped Classical
open Torus.Pencil.Arbor.Depth.Sector Torus.Pencil.Arbor.Depth.BranchRay
variable {p a b j k t d h s n x y q w v : ℕ} [Fact p.Prime] {z g:ℕ→ℤ}
local notation "F" => ZMod p
variable {i l r u o : ZMod p} {U V:Finset ℕ}
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {σ:ℕ→ℕ}
variable {f:ℕ→ZMod p} {v₁ v₂:ZMod p}
open Torus.Pencil.Arbor.Depth.Reciprocal
variable {e c q' w' : ℕ} {X Z:ℤ}


variable {S D:Finset (ZMod p)} {g₁:ℕ→ZMod p}

theorem annihilate (W:∀a<k,∑y∈V,g₁ y^a=0)
    (J:j+D.card<k):∑y∈V,g₁ y^j*(∏d∈D,(g₁ y-d))=0:=by
  induction D using Finset.induction_on generalizing j with
  | empty=>simpa using W j (by simpa using J)
  | @insert a D L ih=>
    rw [card_insert_of_notMem L] at J
    simp_rw [prod_insert L]
    have T (y:ℕ):g₁ y^j*((g₁ y-a)*∏d∈D,(g₁ y-d))=
        g₁ y^(j+1)*(∏d∈D,(g₁ y-d))-a*(g₁ y^j*∏d∈D,(g₁ y-d)):=by ring
    simp_rw [T]
    rw [sum_sub_distrib,←mul_sum,ih (by omega:j+1+D.card<k),
      ih (by omega:j+D.card<k),mul_zero,sub_zero]

theorem vanish_zero (W:∀t∈S,∀u:F,(V.filter (fun y=>f y-t*g₁ y=u)).card=c)
    (J:j<S.card):∑y∈V,g₁ y^j=0:=by
  rcases Nat.eq_zero_or_pos j with rfl|K
  · obtain ⟨t,M⟩:=card_pos.mp J
    have :=moment V _ (W _ M) 0
    simpa [ZMod.card] using this
  exact vanish W K J

theorem separate (W:∀t∈S,∀u:F,(V.filter (fun y=>f y-t*g₁ y=u)).card=c)
    (I:∀y∈V,g₁ y∈D) (L:D.card≤S.card) (u:F):
    p∣(V.filter (fun y=>g₁ y=u)).card:=by
  by_cases P:u∈D
  · have N:∏d∈D.erase u,(u-d)≠0:=Finset.prod_ne_zero_iff.mpr (fun d Y=>
      sub_ne_zero.mpr (mem_erase.mp Y).1.symm)
    have J:0+(D.erase u).card<S.card:=by
      have :=card_pos.mpr (show D.Nonempty from ⟨u,P⟩)
      rw [card_erase_of_mem P]
      omega
    let B (y:ℕ):=∏d∈D.erase u,(g₁ y-d)
    have X:∑y∈V,B y=0:=by
      simpa [B] using annihilate (k:=S.card) (g₁:=g₁)
        (fun _ T=>vanish_zero W T) J
    have Q:∑y∈V with g₁ y=u,B y=0:=by
      rw [←X]
      apply sum_subset (filter_subset _ _)
      intro y Y T
      have Z:g₁ y≠u:=fun E=>T (mem_filter.mpr ⟨Y,E⟩)
      exact prod_eq_zero (mem_erase.mpr ⟨Z,I y Y⟩) (by simp)
    rw [sum_congr rfl (fun y Y=>show B y=∏d∈D.erase u,(u-d) by
      unfold B;rw [show g₁ y=u from (mem_filter.mp Y).2]),sum_const,nsmul_eq_mul] at Q
    exact (CharP.cast_eq_zero_iff F p _).mp ((mul_eq_zero.mp Q).resolve_right N)
  have E:V.filter (fun y=>g₁ y=u)=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro y Y
    obtain ⟨X,rfl⟩:=mem_filter.mp Y
    exact P (I _ X)
  rw [E,card_empty]
  exact dvd_zero _

end Torus.Pencil.Arbor.Depth.BranchRay.Moment

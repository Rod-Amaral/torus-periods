import TorusFiveArborCanopyDigits
namespace Torus.Pencil.Arbor.Depth.Canopy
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
open Torus.PrimeBudget

theorem full_size (S:Solid 3 m f A):groupSize 3 m f A=3^m:=by
  unfold groupSize
  rw [filter_eq_self.mpr,card_range]
  exact fun x X=>S _ (mem_range.mp X)

theorem deep_full (L:Lip 3 z) (G:Gain m D z f A) (S:Solid 3 m f A) (X:x<3^m) (b:ℕ):
    2*m*3^m≤3*Duet.late m b D z x:=by
  induction m generalizing z f x with
  | zero=>simp
  | succ m ih=>
    obtain ⟨i,u,U,rfl⟩:=breakdown X
    have V:Solid 3 m (f ∘ put i) A:=fun _ Y=>S _ (put_lt i Y)
    have W:=ih (L.sub i) (G.down i) V U
    have P:=late_charge L G.share U (S _ X) b
    rw [full_size S,full_size V,pow_succ'] at P
    rw [pow_succ',show 2*(m+1)=2*m+2 by omega,add_mul,mul_left_comm (2*m) 3]
    omega

theorem Blocks.solid (E:Blocks k A 0 f) (X:x<3^k) (C:f x=A):Solid 3 k f A:=by
  have P:0<groupSize 3 k f A:=card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_range.mpr X,C⟩⟩
  have W:=E.resolve_left P.ne'
  intro y Y
  by_contra N
  have H:0<away 3 k f A:=card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr Y,N⟩⟩
  have :=away_sum 3 k f A
  omega

theorem choose_branch (m:ℕ) (f:ℕ→F) (A i:F):
    ∃l:F,groupSize 3 (m+1) f A≤3*groupSize 3 m (f ∘ put l) A ∧
      (groupSize 3 (m+1) f A=3*groupSize 3 m (f ∘ put l) A→l=i):=by
  by_cases H:groupSize 3 (m+1) f A≤3*groupSize 3 m (f ∘ put i) A
  · exact ⟨i,H,fun _=>rfl⟩
  suffices E:∃l:F,groupSize 3 (m+1) f A<3*groupSize 3 m (f ∘ put l) A by
    obtain ⟨l,L⟩:=E
    exact ⟨l,L.le,fun Q=>False.elim (L.ne Q)⟩
  by_contra! R
  have K:=sum_lt_sum (s:=univ) (f:=fun l:F=>3*groupSize 3 m (f ∘ put l) A)
    (g:=fun _:F=>groupSize 3 (m+1) f A) (fun l _=>R l)
    ⟨i,mem_univ _,lt_of_not_ge H⟩
  rw [←mul_sum,←sizes,sum_const,card_univ,ZMod.card,smul_eq_mul] at K
  omega
end Torus.Pencil.Arbor.Depth.Canopy

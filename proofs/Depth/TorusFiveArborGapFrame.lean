import TorusFiveArborGapProduct
namespace Torus.ArcGap
open Finset TangentProof
variable {p:ℕ} [Fact p.Prime] {S:Finset (XY p)} {O u v w:XY p}
local notation "K" => ZMod p
noncomputable section

structure Frame (O:XY p) (W X:XY p→K):Prop where
  vanish : W O=0 ∧ X O=0
  expand : ∀f:XY p→K,Form f → ∃a b:K,∀u,f u=a*W u+b*X u+f O

theorem ev_form (u:XY p) (m:Option K):Form (ev u m):=by
  cases m with
  | none=>exact ⟨-1,0,u.1,fun v=>by rw [ev];ring⟩
  | some m=>exact ⟨-m,1,m*u.1-u.2,fun v=>by rw [ev];ring⟩

theorem ev_zero (u:XY p) (m:Option K):ev u m u=0:=by cases m <;> simp [ev]

theorem frame_ev (O:XY p) (m n:Option K) (N:m≠n):Frame O (ev O m) (ev O n):=by
  refine ⟨⟨ev_zero _ _,ev_zero _ _⟩,?_⟩
  rintro f ⟨a,b,c,h⟩
  cases m <;> cases n
  · exact (N rfl).elim
  · rename_i n
    exact ⟨-a-b*n,b,fun u=>by rw [h,h,ev,ev];ring⟩
  · rename_i m
    exact ⟨b,-a-b*m,fun u=>by rw [h,h,ev,ev];ring⟩
  rename_i m n
  have E:n-m≠0:=sub_ne_zero.mpr (fun z=>N (by rw [z]))
  refine ⟨(a+n*b)/(n-m),b-(a+n*b)/(n-m),fun u=>?_⟩
  rw [h,h,ev,ev]
  field_simp
  ring

def pairForm (S:Finset (XY p)) (u v:XY p):K:=
  (TangentProof.norm S u)⁻¹ * ∏m∈missing S u,ev u m v

theorem pairLines (H:Arc S) (N:S.card=p) (U:u∈S):
    ∃a b:Option K,a≠b ∧ ∀v,pairForm S u v=(TangentProof.norm S u)⁻¹*ev u a v*ev u b v:=by
  obtain ⟨a,b,E,W⟩:=card_eq_two.mp (missing_card (d:=2) H U (by omega))
  refine ⟨a,b,E,fun v=>?_⟩
  simp [pairForm,W,E,mul_assoc]

theorem pairNZ (H:Arc S) (U:u∈S) (V:v∈S) (N:u≠v):pairForm S u v≠0:=by
  intro Z
  have E:pairForm S u v*prodD S u v=1:=identity H U V N
  rw [Z,zero_mul] at E
  exact zero_ne_one E

theorem pairSkew (large:2<p) (H:Arc S) (N:S.card=p) (U:u∈S) (V:v∈S):
    pairForm S u v+pairForm S v u=0:=by
  by_cases E:u=v
  · subst v
    obtain ⟨a,b,_,A⟩:=pairLines H N U
    simp [A,ev_zero]
  have A:pairForm S u v*prodD S u v=1:=identity H U V E
  have B:pairForm S v u*prodD S v u=1:=identity H V U (Ne.symm E)
  rw [TangentProof.flip (d:=2) large (by omega) U V E] at B
  apply mul_right_cancel₀ (prodD_ne H U V E)
  linear_combination A-B

end
end Torus.ArcGap

import TorusFiveArborOrbitRayShape
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable [Fact p.Prime]
local notation "K" => ZMod p
local notation "Pt" => XY p
variable {F G W X₀:XY p→ZMod p} {O j₀ u v:XY p} {S:Finset (XY p)} {k h m:ℕ}

def charts (n:ℕ) (g:ℕ→(ZMod p)[X]) (v:Pt):K:=
   ∑j∈range (n+1),(g j).eval v.1*v.2^j

def View (n:ℕ) (F:Pt→K):Prop:=∃g:ℕ→(ZMod p)[X],(∀j,(g j).natDegree≤n-j) ∧
  (∀j,n<j→g j=0) ∧ ∀v,F v=charts n g v

theorem View.low (n:ℕ) (a:K):View n (fun _=>a):=by
  refine ⟨fun j=>if j=0 then C a else 0,?_,?_,?_⟩
  · intro j;dsimp only;split <;>simp
  · intro j J;dsimp only;rw [ite_eq_right (by omega:j≠0)]
  intro v
  unfold charts
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp
  intro i _ I
  simp [I]

theorem View.add (P:View n F) (Q:View n G):View n (fun x=>F x+G x):=by
  obtain ⟨a,A,B,D⟩:=P
  obtain ⟨b,U,V,E⟩:=Q
  refine ⟨fun j=>a j+b j,fun i=>natDegree_add_le_of_degree_le (A i) (U i),
    fun j J=>by dsimp only;rw [B _ J,V _ J,add_zero],fun x=>?_⟩
  simp only [D,E,charts,eval_add,add_mul,sum_add_distrib]

theorem View.extra (P:View n F) (a b:K):
    View (n+1) (fun x=>F x*(a+b*x.1)):=by
  obtain ⟨g,A,B,D⟩:=P
  let L:=C a+C b*X
  have E:L.natDegree≤1:=natDegree_add_le_of_degree_le (by simp)
    (natDegree_mul_le.trans (by simp))
  refine ⟨fun j=>g j*L,?_,fun j J=>by dsimp only;rw [B j (by omega),zero_mul],?_⟩
  · intro j
    by_cases J:j≤n
    · exact natDegree_mul_le.trans ((Nat.add_le_add (A j) E).trans (by omega))
    dsimp only
    rw [B j (by omega),zero_mul,natDegree_zero]
    omega
  intro v
  dsimp only
  rw [D,charts,charts,sum_range_succ _ (n+1),B (n+1) (by omega),zero_mul,eval_zero,
    zero_mul,add_zero,sum_mul]
  apply sum_congr rfl
  intro j _
  simp [L];ring

theorem View.last (P:View n F) (c:K):
    View (n+1) (fun x=>F x*(c*x.2)):=by
  obtain ⟨g,A,B,D⟩:=P
  let f (j:ℕ):K[X]:=if j=0 then 0 else C c*g (j-1)
  have K₁ (j:ℕ):f (j+1)=C c*g j:=by simp [f]
  refine ⟨f,?_,?_,?_⟩
  · intro j
    unfold f
    split
    · simp
    exact (natDegree_C_mul_le _ _).trans ((A _).trans (by omega))
  · intro j J;unfold f;rw [B _ (by omega),mul_zero,ite_self]
  intro v
  dsimp only
  rw [D,charts,charts,sum_range_succ' _ (n+1),show f 0=0 by simp [f],eval_zero,
    zero_mul,add_zero,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [K₁,eval_mul,eval_C,pow_succ];ring

theorem Shape.view (P:Shape n F):View n F:=by
  induction P with
  | low n a=>exact .low _ _
  | add _ _ J K₁=>exact .add J K₁
  | @step n F G _ T J=>
    obtain ⟨a,b,c,E⟩:=T
    have H:G=fun x=>c+a*x.1+b*x.2:=funext fun x=>by rw [E x];ring
    rw [H]
    simp_rw [mul_add]
    simpa only [mul_add] using (J.extra c a).add (J.last b)

end
end Torus.OrbitRay

import TorusFiveArborOrbitRayView
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable [Fact p.Prime]
local notation "K" => ZMod p
local notation "Pt" => XY p
variable {F G W X₀:XY p→ZMod p} {O j₀ u v:XY p} {S:Finset (XY p)} {k h m:ℕ}

theorem Shape.table (H:Shape (n-1) F) (D:0<n):
    ∃A:Fin n × Fin n→K,∀v:Pt,F v=∑l:Fin n × Fin n,A l*(v.1^l.1.val*v.2^l.2.val):=by
  obtain ⟨g,G,_,W⟩:=H.view
  refine ⟨fun l=>(g l.2.val).coeff l.1.val,fun v=>?_⟩
  rw [W,charts,Nat.sub_add_cancel D,sum_range,Fintype.sum_prod_type,sum_comm
    (f:=fun i j:Fin n=>(g j.val).coeff i.val*(v.1^i.val*v.2^j.val))]
  apply sum_congr rfl
  intro i _
  rw [eval_eq_sum_range' (show (g i.val).natDegree<n by have:=G i.val;omega),
    sum_range,sum_mul]
  exact sum_congr rfl fun _ _=>mul_assoc _ _ _

def tilted (a b x y:K) (v:Pt):K:= a*(v.1-x)+b*(v.2-y)

theorem tilted_form (a b x y:K):Form (tilted a b x y):=by
  refine ⟨a,b,-a*x-b*y,fun v=>?_⟩
  unfold tilted;ring

theorem residual {I:Type} (B:Finset I) (a b:I→K) (x y:K):
    ∃H:Pt→K,Shape (B.card-1) H ∧
      ∀v:Pt, (∏j∈B,tilted (a j) (b j) x y v)=
         (∏j∈B,b j)*(v.2-y)^B.card+(v.1-x)*H v:=by
  induction B using Finset.induction_on with
  | empty=>exact ⟨fun _=>0,.low _ _,fun _=>by simp⟩
  | @insert j B W ih=>
    rw [card_insert_of_notMem W,Nat.add_sub_cancel]
    by_cases V:B.Nonempty
    case neg=>
      rw [not_nonempty_iff_eq_empty.mp V]
      exact ⟨fun _=>a j,.low _ _,fun v=>by simp [tilted];ring⟩
    obtain ⟨H,D,E⟩:=ih
    have Q:Form (fun v:Pt=>v.2-y):=⟨0,1,-y,fun v=>by ring⟩
    have L:=(Shape.power Q B.card).scale (a j*∏k∈B,b k)
    have R:=D.step (tilted_form (a j) (b j) x y)
    rw [Nat.sub_add_cancel (card_pos.mpr V)] at R
    refine ⟨_,L.add R,fun v=>?_⟩
    rw [prod_insert W,prod_insert W,E,pow_succ]
    unfold tilted
    ring

theorem table_row {I:Type} [Fintype I] (D:0<d) (a b:I→Fin d→K) (r t z:I→K):
    ∃h:I→Fin d × Fin d→K,∀i j,
    r i*(∏k,tilted (a i k) (b i k) (t i) (z i) (t j,z j))=
      r i*(∏k,b i k)*(z j-z i)^d + (t j-t i)*row t z h i j:=by
  choose H R W using fun i=>residual univ (a i) (b i) (t i) (z i)
  simp only [card_univ,Fintype.card_fin] at R W
  choose h J using fun i=>((R i).scale (r i)).table D
  refine ⟨h,fun i j=>?_⟩
  have E:r i*H i (t j,z j)=row t z h i j:=J i _
  rw [W,←E]
  simp only
  ring

end
end Torus.OrbitRay

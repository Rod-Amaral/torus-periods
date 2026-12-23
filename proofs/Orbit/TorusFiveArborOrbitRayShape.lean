import TorusFiveArborOrbitRayCost
namespace Torus.OrbitRay
open Finset Polynomial
open scoped Classical
noncomputable section
variable {R : Type} [CommRing R] {w v c : ℕ→R} {d s p a b n j r : ℕ}

variable [Fact p.Prime]
local notation "K" => ZMod p
local notation "Pt" => XY p
variable {F G W X₀:XY p→ZMod p} {O j₀ u v:XY p} {S:Finset (XY p)} {k h m:ℕ}

omit [Fact p.Prime] in
inductive Shape : ℕ→(XY p→ZMod p)→Prop where
  | low (n:ℕ) (r:ZMod p) : Shape n (fun _=>r)
  | add {n:ℕ} {F G:XY p→ZMod p} : Shape n F → Shape n G → Shape n (fun x=>F x+G x)
  | step {n:ℕ} {F G:XY p→ZMod p} : Shape n F → Form G → Shape (n+1) (fun x=>F x*G x)

theorem Shape.scale (Q:Shape n F) (c:K):Shape n (fun x=>c*F x):=by
  induction Q with
  | low n v=>exact .low _ _
  | add _ _ J L=>simp_rw [mul_add];exact .add J L
  | step _ D J=>simp_rw [←mul_assoc];exact .step J D

theorem Shape.raise (Q:Shape n F):Shape (n+1) F:=by
  simpa only [mul_one] using (Q.step (G:=fun _=>1) ⟨0,0,1,by simp⟩)

theorem Shape.mono (Q:Shape n F) (H:n≤m):Shape m F:=by
  induction m,H using Nat.le_induction with
  | base=>exact Q
  | succ _ _ ih=>exact ih.raise

theorem Shape.mul (Q:Shape n F) (W:Shape m G):Shape (n+m) (fun x=>F x*G x):=by
  induction W with
  | low m r=>simpa only [mul_comm r] using ((Q.mono (Nat.le_add_right n m)).scale r)
  | add _ _ I J=>simp_rw [mul_add];exact .add I J
  | step _ B I=>simp_rw [←mul_assoc];exact .step I B

theorem Shape.neg (Q:Shape n F):Shape n (fun x=>-F x):=by simpa using Q.scale (-1)

theorem Shape.sub (Q:Shape n F) (T:Shape n G):Shape n (fun x=>F x-G x):=by
  simp_rw [sub_eq_add_neg];exact .add Q T.neg

theorem Shape.sum {I:Type} {f:I→XY p→ZMod p} {U:Finset I}
    (P:∀i∈U,Shape n (f i)):Shape n (fun x=>∑i∈U,f i x):=by
  induction U using Finset.induction_on with
  | empty=>simpa using (Shape.low n (0:K))
  | @insert i U H ih=>
    simp_rw [sum_insert H]
    exact .add (P i (mem_insert_self _ _)) (ih fun j J=>P j (mem_insert_of_mem J))

theorem Shape.prod {I:Type} {f:I→XY p→ZMod p} {U:Finset I}
    (P:∀i∈U,Form (f i)):Shape U.card (fun x=>∏i∈U,f i x):=by
  induction U using Finset.induction_on with
  | empty=>simpa using (Shape.low 0 (1:K))
  | @insert i U H ih=>
    simp_rw [prod_insert H,card_insert_of_notMem H,mul_comm (f i _)]
    exact .step (ih fun j J=>P j (mem_insert_of_mem J)) (P i (mem_insert_self _ _))

theorem Shape.power (Q:Form F) (n:ℕ):Shape n (fun x=>F x^n):=by
  induction n with
  | zero=>simpa using (Shape.low 0 (1:K))
  | succ n ih=>simp_rw [pow_succ];exact .step ih Q

theorem Shape.linear (Q:Form F):Shape 1 F:=by simpa only [pow_one] using Shape.power Q 1

end
end Torus.OrbitRay

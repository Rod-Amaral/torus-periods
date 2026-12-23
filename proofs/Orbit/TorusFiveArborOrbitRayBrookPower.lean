import TorusFiveArborOrbitRayBrook
namespace Torus.Duplex.Ridge.Brook
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {B T:Finset (G q)}


theorem power_mul (V:f∈B^m) (W:g∈B^n):f*g∈B^(m+n):=by
  rw [pow_add]
  exact mem_mul.mpr ⟨f,V,g,W,rfl⟩

theorem Strong.identity (L:Strong B K) (m:ℕ):(1:G q)∈B^m:=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [pow_succ]
    exact mem_mul.mpr ⟨1,ih,1,L.one,one_mul _⟩

theorem Strong.lift (L:Strong B K) (W:g∈B^m) (M:m≤n):g∈B^n:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le M
  simpa only [mul_one] using power_mul W (L.identity j)

theorem Strong.raised (L:Strong B K) (W:g∈B) (J:1≤m):g∈B^m:=
  L.lift (m:=1) (by rwa [pow_one]) J

theorem Strong.reverse (L:Strong B K) (W:g∈B^m):g⁻¹∈B^m:=by
  induction m generalizing g with
  | zero=>simp at W;rw [W];simp
  | succ m ih=>
    rw [pow_succ] at W
    obtain ⟨u,U,v,V,rfl⟩:=mem_mul.mp W
    rw [mul_inv_rev,pow_succ']
    exact mem_mul.mpr ⟨v⁻¹,L.inv v V,u⁻¹,ih U,rfl⟩

theorem Strong.conjugate (L:Strong B K) (A:f∈B^m) (D:g∈B^n):
    conj f g∈B^(m+n+m):=power_mul (power_mul A D) (L.reverse A)

theorem Strong.comm (L:Strong B K) (A:f∈B^m) (D:g∈B^n):
    f*g*f⁻¹*g⁻¹∈B^(m+n+m+n):=power_mul (L.conjugate A D) (L.reverse D)

theorem Strong.stabilize (L:Strong B K) (p:Pt q):q≤K^43*(stay B p).card:=by
  let V:=fun r=>B.filter (fun g=>act g p=r)
  have E:∑r,(V r).card=B.card:=by
    have H:=sum_card_fiberwise_eq_card_filter B univ (fun g=>act g p)
    simpa [V] using H
  have P (r:Pt q):(V r).card≤(stay B p).card:=by
    by_cases C:(V r).Nonempty
    · obtain ⟨f,J⟩:=C
      obtain ⟨I,Q⟩:=mem_filter.mp J
      apply card_le_card_of_injOn (fun g=>f⁻¹*g)
      · intro g J
        obtain ⟨G,W⟩:=mem_filter.mp J
        refine mem_filter.mpr ⟨?_,?_⟩
        · rw [sq]
          exact mem_mul.mpr ⟨_,L.inv f I,_,G,rfl⟩
        change act (f⁻¹*g) p=p
        rw [act_mul,W,←Q,cancel]
      exact fun _ _ _ _ Z=>mul_left_cancel Z
    rw [not_nonempty_iff_eq_empty.mp C,card_empty]
    omega
  have J:=sum_le_card_nsmul univ (fun r=>(V r).card) (stay B p).card (fun r _=>P r)
  rw [E,smul_eq_mul,card_univ] at J
  simp only [Pt,Fintype.card_option,ZMod.card] at J
  have Q:0<q:=(Fact.out:q.Prime).pos
  have C:q+1≤K*q:=by have :=L.big;nlinarith
  apply Nat.le_of_mul_le_mul_left _ Q
  rw [←sq]
  exact L.size.trans ((Nat.mul_le_mul_left _ (J.trans (Nat.mul_le_mul_right _ C))).trans
    (le_of_eq (by ring)))

set_option exponentiation.threshold 650000 in
theorem Strong.large (L:Strong B K) (p:Pt q):2≤(stay B p).card:=by
  have P:=L.big
  have H:K^43<q:=(Nat.pow_le_pow_right (n:=K) (by omega) (by decide:43≤30000)).trans_lt L.huge
  by_contra! R
  exact H.not_ge ((L.stabilize p).trans ((Nat.mul_le_mul_left _ (show (stay B p).card≤1 by omega)).trans
    (by rw [mul_one])))

end
end Torus.Duplex.Ridge.Brook

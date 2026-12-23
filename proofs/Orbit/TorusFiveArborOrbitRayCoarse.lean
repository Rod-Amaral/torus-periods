import TorusFiveArborOrbitRayPoint

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {m n r s:ℕ} {I:Type}  {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {V:Finset I}

theorem coarse_member [NeZero m] (h:n∣m) (a x:ℤ):
    ((x:ZMod m).val:ℤ) ≡ a [ZMOD n] ↔ x ≡ a [ZMOD n]:=by
  have B:((x:ZMod m).val:ℤ) ≡ x [ZMOD m]:=by
    rw [←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val]
  have C:=B.of_dvd (show (n:ℤ)∣m by exact_mod_cast h)
  exact ⟨fun z=>C.symm.trans z,fun z=>C.trans z⟩

theorem Calm.reduce [NeZero m] (H:Calm m V f) (h:n∣m):Calm n V f:=by
  intro c a
  let G (i:I):ZMod m:=((f i).1-c*(f i).2:ℤ)
  let T:=univ.filter fun z:ZMod m=>(z.val:ℤ) ≡ a [ZMOD n]
  have B (z:ZMod m) (_:z∈T):2∣(V.filter fun i=>G i=z).card:=by
    have H₀:=H c z.val
    simp only [tiltLoad,←ZMod.intCast_eq_intCast_iff,Int.cast_natCast,ZMod.natCast_zmod_val] at H₀
    exact H₀
  have E:=dvd_sum B
  rw [sum_card_fiberwise_eq_card_filter] at E
  have F (i):G i∈T ↔ (f i).1-c*(f i).2 ≡ a [ZMOD n]:=by
    simp only [T,G,mem_filter,mem_univ,true_and,coarse_member h]
  simp_rw [F] at E
  exact E

theorem q_step (hn:0<n) (V:Finset I) (f:I→Point) (a b:ℤ):
    (∑ c:Q, tiltLoad (n*q) V f (n*c.val) (a-(n:ℤ)*c.val*b))+loadAt n q V f a b=
    q*loadAt (n*q) q V f a b+tiltLoad n V f 0 a:=by
  simp only [tiltLoad,loadAt,card_filter]
  rw [sum_comm]
  simp_rw [point_step hn]
  rw [sum_add_distrib,←mul_sum,add_assoc]
  apply congrArg₂ Nat.add
  · apply congrArg (q*·)
    apply sum_congr rfl
    intro i _
    unfold joint
    split_ifs <;> rfl
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  simp only [zero_mul,sub_zero]
  unfold joint
  split_ifs <;> first | rfl | tauto

theorem Calm.step (hn:0<n) (ho:2<q) (H:Calm (n*q) V f) (a b:ℤ):
    loadAt (n*q) q V f a b % 2=loadAt n q V f a b % 2:=by
  have E:=q_step (q:=q) hn V f a b
  have D:=dvd_sum (s:=univ) (fun c (_:c∈(univ:Finset Q))=>H (n*c.val) (a-(n:ℤ)*c.val*b))
  have:NeZero (n*q):=⟨(Nat.mul_pos hn (Tree.prime q).pos).ne'⟩
  have T:=H.reduce (dvd_mul_right n q) 0 a
  have odd:¬2∣q:=fun e=>ho.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (Tree.prime q)).mp e)
  have w:q%2=1:=by omega
  have u:=Nat.mul_mod q (loadAt (n*q) q V f a b) 2
  rw [w,one_mul,Nat.mod_mod] at u
  omega

end
end Torus.OrbitRay

import TorusFiveArborOrbitRaySparse

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {m n r s:ℕ} {I:Type} [Fintype I]  {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {V:Finset I}

local notation "M" => ZMod m

def Controls (W:ℕ→Finset (XY p)) (r c:ℕ):Prop:=
  ∀a b:ℕ,a≡b [MOD r] → (apartSet (W a) (W b)).card≤c

variable {W:ℕ→Finset (XY p)} {c u:ℕ}

omit [Fact p.Prime] in
theorem Controls.link (h:Controls W m c) (h':Controls W n u):
    Controls W (m.gcd n) (c+u):=by
  intro a b e
  obtain ⟨z,x,y⟩:=Nat.chineseRemainder' e
  have E:apartSet (W a) (W b)⊆apartSet (W a) (W z) ∪ apartSet (W z) (W b):=by
    intro w
    simp only [apartSet,mem_union,mem_sdiff]
    tauto
  exact (card_le_card E).trans ((card_union_le _ _).trans (Nat.add_le_add (h _ _ x.symm) (h' _ _ y)))

omit [Fact p.Prime] in
theorem Controls.combine (h:Controls W m 0) (b:ℕ→ℕ)
    (G:∀q:ℕ,Nat.Prime q→q∣m→∃r,¬q∣r ∧ Controls W r (b q)) (hm:0<m):
    Controls W 1 (∑q∈m.primeFactors,b q):=by
  have E (S:Finset ℕ) (H:S⊆m.primeFactors):
      ∃r,r∣m ∧ (∀q∈S,¬q∣r) ∧ Controls W r (∑q∈S,b q):=by
    induction S using Finset.induction_on with
    | empty=>
      rw [sum_empty]
      exact ⟨m,dvd_refl m,by simp,h⟩
    | @insert q S ne ih=>
      obtain ⟨pq,dv,_⟩:=Nat.mem_primeFactors.mp (H (mem_insert_self ..))
      obtain ⟨r,nr,K⟩:=G q pq dv
      obtain ⟨t,tm,nt,L⟩:=ih (subset_trans (subset_insert ..) H)
      rw [sum_insert ne]
      refine ⟨r.gcd t,(Nat.gcd_dvd_right r t).trans tm,?_,K.link L⟩
      intro a ha v
      rcases mem_insert.mp ha with e|e
      · exact nr (e ▸ v.trans (Nat.gcd_dvd_left r t))
      exact nt _ e (v.trans (Nat.gcd_dvd_right r t))
  obtain ⟨r,dr,nr,K⟩:=E m.primeFactors (by rfl)
  have e:r=1:=by
    by_contra v
    obtain ⟨q,Pq,dv⟩:=Nat.exists_prime_and_dvd v
    exact nr q (Nat.mem_primeFactors.mpr ⟨Pq,dv.trans dr,hm.ne'⟩) dv
  rwa [e] at K

theorem stride [NeZero m] (H:Multi m n p d f) (ho:2<q) (R:r*q^k=m)
    (G:Sparse m q p d f):
    Controls (fun x:ℕ=>scene p f (x:M)) r (2*(q*(m*(m+d)))):=by
  intro a b e
  have E: (a:ℤ) ≡ (b:ℤ) [ZMOD r]:=Int.natCast_modEq_iff.mpr e
  have C:=sum_le_sum (s:=univ) (fun v (_:v∈(univ:Finset Q))=>single_bound H ho R E v.val G)
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul,mul_left_comm q 2] at C
  have D:=scene_dispute (m:=m) (p:=p) (f:=f) q a b
  rw [Int.cast_natCast,Int.cast_natCast] at D
  exact (card_le_card D).trans (card_biUnion_le.trans C)

end
end Torus.OrbitRay

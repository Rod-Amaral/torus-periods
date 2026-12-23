import TorusFiveBurstCandidates
namespace Torus.Distribution
open Finset
open scoped Classical
variable {N Y K D d m p q r n t k a b x y : ℕ} {S T:Finset ℕ}

variable {i j u v:ℕ}


theorem combined (pk:0<k) (wide:193*k*(t+2)≤n) (big:4^n≤N) :
    ∃ S:Finset ℕ, S⊆smallFirst k N ∧ t*4^n≤16*n*S.card ∧
        ∀ j, t+3 ≤ j → Disjoint S (candidates j k N) := by
  induction t with
  | zero=>exact ⟨∅,by simp,by simp,by simp⟩
  | succ t ih =>
    have e:193*k*(t+3)≤n:=wide
    obtain ⟨S,sub,c,u⟩:=ih ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans wide)
    have v:=candidate_many pk (by omega:3 ≤ t+3) e big
    refine ⟨S∪candidates (t+3) k N, union_subset sub (filter_subset _ _),?_,?_⟩
    · rw [card_union_of_disjoint (u _ le_rfl),mul_add,Nat.succ_mul]
      exact Nat.add_le_add c v
    intro j hj
    exact disjoint_union_left.mpr ⟨u j (by omega),candidate_disjoint (by omega) _ _⟩

theorem positive_near (pk:0<k) (big:4^(193*k*6)≤N) :
    N≤24704*k*(smallFirst k N).card := by
  let n:=Nat.log 4 N
  have large:193*k*6≤n:=Nat.le_log_of_pow_le (by decide) big
  have a:4^n≤N:=Nat.pow_log_le_self _ (ne_of_gt (lt_of_lt_of_le (by positivity) big))
  have b:N≤4^n*4:=by rw [←pow_succ];exact (Nat.lt_pow_succ_log_self (by decide) _).le
  have pos:0<193*k:=by omega
  let t:=n/(193*k)-2
  have h:6≤n/(193*k):=(Nat.le_div_iff_mul_le pos).mpr ((mul_comm _ _).le.trans large)
  have e:t+2=n/(193*k):=Nat.sub_add_cancel (by omega)
  have ht:4≤t:=by omega
  have lo:193*k*(t+2)≤n := by rw [e];exact Nat.mul_div_le _ _
  have hi:n≤386*k*t := by
    apply (Nat.lt_mul_div_succ n pos).le.trans
    have le:n/(193*k)+1≤2*t:=by omega
    exact (Nat.mul_le_mul_left _ le).trans (by ring_nf;exact le_rfl)
  obtain ⟨S,sub,c,_⟩:=combined pk lo a
  apply Nat.le_of_mul_le_mul_left _ (by omega:0<t)
  calc
    _ ≤ t*(4^n*4):=Nat.mul_le_mul_left _ b
    _ = t*4^n*4:=by ring
    _ ≤ 16*n*S.card*4:=Nat.mul_le_mul_right _ c
    _ ≤ 16*(386*k*t)*(smallFirst k N).card*4:=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) (card_le_card sub))
    _ = _ := by ring

#print axioms positive_near
end Torus.Distribution

import TorusFiveDensitySmooth
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}

def mass (S:Finset ℕ) (N:ℕ) := ∑ p∈S,N/p
def score (S:Finset ℕ) (m:ℕ) := (S.filter (fun p => p∣m)).card

theorem total (S:Finset ℕ) (N:ℕ) : ∑ m∈upto N,score S m=mass S N := by
  simp only [score,card_filter]
  rw [sum_comm]
  unfold mass
  exact sum_congr rfl fun p _ => by rw [←card_filter,hits]

theorem mass_scale (dv:∀ p∈S,p∣N) (Y:ℕ) : N*mass S Y≤Y*mass S N := by
  rw [mass,mass,mul_sum,mul_sum]
  apply sum_le_sum
  intro p hp
  calc
    _ = (p*(N/p))*(Y/p) := by rw [Nat.mul_div_cancel' (dv p hp)]
    _ = (p*(Y/p))*(N/p) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_div_le Y p)

theorem one_block (t:ℕ) (big:1<t) :
    ∃ S:Finset ℕ,(∀ p∈S, p.Prime ∧ t<p) ∧ ∀ N:ℕ,(∀ p∈S,p∣N) → N≤2*mass S N := by
  let Y := t^32
  let S := (upto Y).filter (fun p => p.Prime ∧ t<p)
  let A := (upto Y).filter (fun m => score S m=0)
  have size : 16≤Y := le_trans (by decide : 16≤2^32) (Nat.pow_le_pow_left big 32)
  have fine (m:ℕ) (hm:m∈A) (p:ℕ) (pr:p.Prime) (d:p∣m) : p≤t := by
    obtain ⟨mem,e⟩ := mem_filter.mp hm
    obtain ⟨pos,le⟩ := mem_upto.mp mem
    by_contra! no
    have hs : p∈S := mem_filter.mpr ⟨mem_upto.mpr ⟨pr.pos,(Nat.le_of_dvd pos d).trans le⟩,pr,no⟩
    have lt : 0<score S m := card_pos.mpr ⟨p,mem_filter.mpr ⟨hs,d⟩⟩
    omega
  have sm := sparse (Y:=t) (K:=1) (D:=4) (by omega : 1<Y) (by omega)
    (by rw [pow_one]) size (by decide) (filter_subset _ (upto Y)) fine (by decide)
  have rest : ((upto Y).filter (fun m => ¬score S m=0)).card ≤ mass S Y := by
    rw [←total,card_filter]
    apply sum_le_sum
    intro m _
    split <;> omega
  have sz := card_filter_add_card_filter_not (s:=upto Y) (fun m => score S m=0)
  rw [size_upto] at sz
  change 4*((upto Y).filter (fun m => score S m=0)).card≤2*Y at sm
  have lo : Y≤2*mass S Y := by omega
  refine ⟨S,fun _ h => (mem_filter.mp h).2,?_⟩
  intro N dv
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<Y)
  calc
    _ ≤ 2*(N*mass S Y) := by rw [mul_comm Y,mul_left_comm];exact Nat.mul_le_mul_left N lo
    _ ≤ 2*(Y*mass S N) := Nat.mul_le_mul_left 2 (mass_scale dv Y)
    _ = _ := by ring

#print axioms one_block
end Torus.Distribution

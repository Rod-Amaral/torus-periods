import TorusFiveScaleIndex
namespace Torus.Distribution
open Finset
variable {N Y K D d m p q r n t:ℕ} {S T:Finset ℕ}
open scoped Classical

def within (D m:ℕ) : Prop :=
  heightIndex m < 130*D*exponent m ∧ exponent m ≤ 128*heightIndex m+262

theorem band (pd:1<D) (h:scaleTop (130*D)≤N) :
    D*((upto N).filter (fun m => 1<m ∧ ¬within D m)).card ≤ 9*N := by
  obtain ⟨len,hn,lo⟩ := index_much pd h
  let t := heightIndex N
  let K := t / (130*D)
  have pd' : 0<130*D := by omega
  have pk : 0<K := Nat.div_pos lo pd'
  have k : 130*(K*D)≤t := by rw [mul_comm K, ←mul_assoc]; exact Nat.mul_div_le t (130*D)
  have next : t<130*D*(K+1) := by
    rw [mul_add,mul_one]
    exact Nat.lt_mul_div_succ t pd' |>.trans_eq (by ring)
  obtain ⟨l,u⟩ := index_bounds hn
  have ll : scaleTop (130*(K*D))≤scaleTop t :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) k)
  have base := small_rare pd pk (ll.trans l)
  have big := large_rare (by omega : 0<N) u.le
  have above : D*(huge (t+1) N).card≤4*N :=
    (Nat.mul_le_mul_right _ (show D≤rate (t+1) by unfold rate t;omega)).trans big
  let W := (upto N).filter (fun m => m^2<N)
  have few : D*W.card≤N := small_count len (by omega) (filter_subset _ _) (fun _ hm => (mem_filter.mp hm).2)
  have sub : (upto N).filter (fun m => 1<m ∧ ¬within D m) ⊆
      (exceptional K N ∪ huge (t+1) N) ∪ W := by
    intro m hm
    obtain ⟨mem,hi,fail⟩ := mem_filter.mp hm
    by_cases sm:m^2<N
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,sm⟩)
    apply mem_union_left
    by_cases v:exponent m ≤ K
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,hi,(exponent_iff hi).mp v⟩)
    apply mem_union_right
    refine mem_filter.mpr ⟨mem,hi,lt_of_not_ge ?_⟩
    intro e
    have low := (index_mono (mem_upto.mp mem).2).trans_lt
      (next.trans_le (Nat.mul_le_mul_left _ (lt_of_not_ge v)))
    have high : exponent m ≤ 2*rate (t+1)+2 := (Nat.clog_le_iff_le_pow hi).mpr e
    have adj := index_near hn (le_of_not_gt sm)
    exact fail ⟨low,by unfold rate t at high;omega⟩
  have card := ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have g := Nat.mul_le_mul_left D card
  rw [mul_add,mul_add] at g
  omega

#print axioms band
end Torus.Distribution

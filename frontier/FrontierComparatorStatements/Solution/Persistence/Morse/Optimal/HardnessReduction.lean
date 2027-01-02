import TDAFrontier.Persistence.Morse.Optimal.HardnessReduction

open Cslib.Encoding Turing.MultiTapeTM _root_.TDA.Persistence.Morse.Optimal

namespace ComparatorStatement.TDA.Persistence.Morse.Optimal

theorem morse_hard : Cslib.Complexity.NPHard encMorse morseYes := by
  exact _root_.TDA.Persistence.Morse.Optimal.morse_hard

end ComparatorStatement.TDA.Persistence.Morse.Optimal

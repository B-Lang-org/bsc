sim cd d
sim step 2
puts "get_data=[sim get [sim lookup get_data]]"
puts "take_data=[sim get [sim lookup take_data]]"
# Bluesim has one symbol for a method result with several ports.  It is named
# after the first port of non-zero width and holds the whole result (a and b).
puts "getTwo_a=[sim get [sim lookup getTwo_a]]"
puts "r=[sim get [sim lookup r]]"
